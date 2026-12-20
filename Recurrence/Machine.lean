import Mathlib.Data.Fintype.Sum

/-!
# Uniform oracle machines on bit strings

A configuration consists of a finite control and three stacks of bits. The first
stack initially holds the input, with its first bit on top. A transition can see
only the three top symbols (including empty) and the membership bit for the third
stack. Each stack can gain or lose at most one bit. The oracle is read-only and
the machine pays for writing the query. Halting costs one step.

The control type is required to be finite in `InOracleP`. Thus its transition
function is a fixed finite table, even though its Lean description is a function.
-/

namespace Recurrence.Complexity

abbrev Word := List Bool

structure Tapes where
  input : Word
  work : Word
  query : Word

def Tapes.start (w : Word) : Tapes := ⟨w, [], []⟩

inductive Edit where
  | keep
  | pop
  | push (b : Bool)

def Edit.apply : Edit → Word → Word
  | .keep, w => w
  | .pop, w => w.tail
  | .push b, w => b :: w

def Tapes.edit (t : Tapes) (a b c : Edit) : Tapes :=
  ⟨a.apply t.input, b.apply t.work, c.apply t.query⟩

inductive Action (Q : Type) where
  | halt (b : Bool)
  | move (next : Q) (input work query : Edit)

structure Machine (Q : Type) where
  start : Q
  code : Q → Option Bool → Option Bool → Option Bool → Bool → Action Q

open Classical in
noncomputable def answer (O : Word → Prop) (w : Word) : Bool := decide (O w)

theorem answer_true (O : Word → Prop) (w : Word) : answer O w = true ↔ O w := by
  simp [answer]

variable {Q R : Type}

noncomputable def Machine.read (M : Machine Q) (O : Word → Prop) (q : Q) (t : Tapes) :
    Action Q :=
  M.code q t.input.head? t.work.head? t.query.head? (answer O t.query)

/-- A complete run with an exact step count, decision bit and final stacks. -/
inductive Runs (O : Word → Prop) (M : Machine Q) : Q → Tapes → ℕ → Bool → Tapes → Prop
  | done {q t b} (h : M.read O q t = .halt b) : Runs O M q t 1 b t
  | more {q t r a b c n v out} (h : M.read O q t = .move r a b c)
      (go : Runs O M r (t.edit a b c) n v out) : Runs O M q t (n+1) v out

/-- One machine and one exponent must work on every bit string. -/
def InOracleP (O L : Word → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Machine Q) (k : ℕ), ∀ w : Word,
    ∃ n b out, Runs O M M.start (Tapes.start w) n b out ∧
      n ≤ (w.length + 2)^k ∧ (b = true ↔ L w)

variable {O : Word → Prop} {M : Machine Q} {q : Q} {t out : Tapes} {n : ℕ} {v : Bool}

/-- Two complete runs from the same configuration agree, even on elapsed time. -/
theorem Runs.deterministic (h : Runs O M q t n v out)
    {n' v' out'} (h' : Runs O M q t n' v' out') :
    n = n' ∧ v = v' ∧ out = out' := by
  induction h generalizing n' v' out' with
  | done h =>
    cases h' with
    | done e => rw [h] at e; cases e; exact ⟨rfl, rfl, rfl⟩
    | more e _ => rw [h] at e; cases e
  | more h _ ih =>
    cases h' with
    | done e => rw [h] at e; cases e
    | more e h' =>
      rw [h] at e
      cases e
      obtain ⟨rfl, rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl, rfl⟩

theorem Edit.length_le (a : Edit) (w : Word) : (a.apply w).length ≤ w.length + 1 := by
  cases a <;> simp [Edit.apply]; omega

/-- The output of a first stage has to fit in the input plus the steps paid. -/
theorem Runs.input_length (h : Runs O M q t n v out) :
    out.input.length ≤ t.input.length + n := by
  induction h with
  | done => omega
  | @more q t r a b c n v out _ _ ih =>
    change out.input.length ≤ (a.apply t.input).length + n at ih
    have := a.length_le t.input
    omega

/-- The stacks reached after exactly the given number of moves. -/
inductive Visits (O : Word → Prop) (M : Machine Q) : Q → Tapes → ℕ → Tapes → Prop
  | here {q : Q} {t : Tapes} : Visits O M q t 0 t
  | next {q : Q} {t : Tapes} {r : Q} {a b c : Edit} {n : ℕ} {u : Tapes} (h : M.read O q t = .move r a b c)
      (go : Visits O M r (t.edit a b c) n u) : Visits O M q t (n + 1) u

/-- Even the longest intermediate oracle word is bounded by elapsed time. -/
theorem Visits.query_length {u : Tapes} (h : Visits O M q t n u) :
    u.query.length ≤ t.query.length + n := by
  induction h with
  | here => omega
  | @next q t r a b c n u _ _ ih =>
    change u.query.length ≤ (c.apply t.query).length + n at ih
    have := c.length_le t.query
    omega

theorem Visits.before_halt {u : Tapes} {m : ℕ}
    (h : Visits O M q t m u) (hs : Runs O M q t n v out) : m < n := by
  induction h generalizing n with
  | here => cases hs <;> omega
  | next h _ ih =>
    cases hs with
    | done e => rw [h] at e; cases e
    | more e h' =>
      rw [h] at e
      cases e
      exact Nat.succ_lt_succ (ih h')

theorem Runs.query_lt {w : Word} {u : Tapes} {m : ℕ}
    (h : Runs O M M.start (Tapes.start w) n v out)
    (hv : Visits O M M.start (Tapes.start w) m u) : u.query.length < n := by
  have he := hv.query_length
  change u.query.length ≤ 0 + m at he
  have := hv.before_halt h
  omega

namespace Machine

/-- Run the second machine on the stacks left by a successful first stage. -/
def chain (A : Machine Q) (B : Machine R) : Machine (Q ⊕ R) where
  start := .inl A.start
  code s i j k o := match s with
    | .inl q => match A.code q i j k o with
      | .halt false => .halt false
      | .halt true => .move (.inr B.start) .keep .keep .keep
      | .move r x y z => .move (.inl r) x y z
    | .inr q => match B.code q i j k o with
      | .halt b => .halt b
      | .move r x y z => .move (.inr r) x y z

variable {A : Machine Q} {B : Machine R}

private theorem liftRight (A : Machine Q) {r : R} (h : Runs O B r t n v out) :
    Runs O (chain A B) (.inr r) t n v out := by
  induction h with
  | done h => exact .done (by unfold read at *; simp only [chain, h])
  | more h _ ih =>
    exact .more (by unfold read at *; simp only [chain, h]) ih

/-- Rejection ends the composite run with exactly the original cost. -/
theorem chain_reject (B : Machine R) (h : Runs O A q t n false out) :
    Runs O (chain A B) (.inl q) t n false out := by
  generalize hv : false = v at h
  induction h with
  | done h =>
    cases hv
    exact .done (by unfold read at *; simp only [chain, h])
  | more h _ ih =>
    exact .more (by unfold read at *; simp only [chain, h]) (ih hv)

/-- The first halt becomes the transition to stage two. No tape is copied for free. -/
theorem chain_accept {m : ℕ} {mid : Tapes}
    (h : Runs O A q t n true mid) (g : Runs O B B.start mid m v out) :
    Runs O (chain A B) (.inl q) t (n + m) v out := by
  generalize hv : true = b at h
  induction h with
  | done h =>
    cases hv
    rw [Nat.one_add]
    exact .more (r := .inr B.start) (a := .keep) (b := .keep) (c := .keep)
      (by unfold read at *; simp only [chain, h]) (liftRight A g)
  | more h _ ih =>
    rw [Nat.succ_add]
    exact .more (by unfold read at *; simp only [chain, h]) (ih g hv)

end Machine

end Recurrence.Complexity
