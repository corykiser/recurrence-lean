import Recurrence.Circuits
import Mathlib.Data.Matrix.Basic

/-!
# Shared registers for exact arithmetic

The underlying rational instructions refer to registers by their distance from
the stack top. Here we keep a stable index for each register, counting from the
oldest. Adding further gates preserves all existing stable addresses.
-/

namespace Recurrence.Complexity.TermCircuit

open Circuits

/-- The second program extends the first with zero or more gates. -/
def Extends (p q : RatProg) : Prop := ∃ s, q = s ++ p

theorem Extends.refl (p : RatProg) : Extends p p := ⟨[], rfl⟩

theorem Extends.trans {p q r : RatProg} (h : Extends p q) (g : Extends q r) :
    Extends p r := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, rfl⟩ := g
  exact ⟨t ++ s, (List.append_assoc ..).symm⟩

/-- Convert a stable address to an index relative to the current top. -/
def addr (p : RatProg) (i : ℕ) := p.length - (i + 1)

structure Holds (p : RatProg) (i : ℕ) (x : ℚ) : Prop where
  valid : i < p.length
  value : evalRat p (addr p i) = x

theorem Holds.bound {p : RatProg} {i : ℕ} {x : ℚ} (h : Holds p i x) :
    addr p i < p.length := by
  have := h.valid
  unfold addr
  omega

private theorem old (s p : RatProg) (i : ℕ) :
    evalRat (s ++ p) (i + s.length) = evalRat p i := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Holds.extend {p q : RatProg} {i : ℕ} {x : ℚ} (h : Holds p i x)
    (he : Extends p q) : Holds q i x := by
  obtain ⟨s, rfl⟩ := he
  have hv := h.valid
  have ha : addr (s ++ p) i = addr p i + s.length := by
    unfold addr
    rw [List.length_append]
    omega
  exact ⟨by rw [List.length_append]; omega, by rw [ha, old, h.value]⟩

/-- A scalar builder appends a nonempty block of bounded size. -/
structure Built (p q : RatProg) (x : ℚ) (k : ℕ) : Prop where
  extendsOld : Extends p q
  safe : Safe q
  nonempty : q ≠ []
  value : evalRat q 0 = x
  length : q.length ≤ p.length + k

theorem Built.holds {p q : RatProg} {x : ℚ} {k : ℕ} (h : Built p q x k) :
    Holds q (q.length - 1) x := by
  have hl := List.length_pos_iff.mpr h.nonempty
  refine ⟨by omega, ?_⟩
  rw [show addr q (q.length - 1) = 0 by unfold addr; omega, h.value]

variable {I : Type}

/-- Compute a dot product over the selected positions in two register banks. -/
def dot (p : RatProg) (a b : I → ℕ) : List I → RatProg
  | [] => .zero :: p
  | i :: is =>
    let q := dot p a b is
    .add 0 1 :: .mul (addr q (a i)) (addr q (b i)) :: q

theorem dot_built {p : RatProg} {a b : I → ℕ} {u v : I → ℚ} (hp : Safe p)
    (ha : ∀ i, Holds p (a i) (u i)) (hb : ∀ i, Holds p (b i) (v i)) (is : List I) :
    Built p (dot p a b is) (is.map (fun i => u i * v i)).sum (2 * is.length + 1) := by
  induction is with
  | nil => exact ⟨⟨[.zero], rfl⟩, ⟨hp, trivial⟩, List.cons_ne_nil _ _, rfl, le_rfl⟩
  | cons i is ih =>
    let q := dot p a b is
    have hav := (ha i).extend ih.extendsOld
    have hbv := (hb i).extend ih.extendsOld
    let g := RatGate.mul (addr q (a i)) (addr q (b i))
    have hn : 0 < q.length := List.length_pos_iff.mpr ih.nonempty
    refine ⟨ih.extendsOld.trans ⟨[.add 0 1, g], rfl⟩,
      ⟨⟨ih.safe, hav.bound, hbv.bound⟩, ?_⟩, List.cons_ne_nil _ _, ?_, ?_⟩
    · change 0 < (g :: q).length ∧ 1 < (g :: q).length
      rw [List.length_cons]
      omega
    · change evalRat q (addr q (a i)) * evalRat q (addr q (b i)) + evalRat q 0 = _
      dsimp only [q]
      rw [hav.value, hbv.value, ih.value, List.map_cons, List.sum_cons]
    · have := ih.length
      simp only [dot, List.length_cons]
      omega

theorem dot_fin {d : ℕ} {p : RatProg} {a b : Fin d → ℕ} {u v : Fin d → ℚ}
    (hp : Safe p) (ha : ∀ i, Holds p (a i) (u i)) (hb : ∀ i, Holds p (b i) (v i)) :
    Built p (dot p a b (List.finRange d)) (∑ i, u i * v i) (2 * d + 1) := by
  have h := dot_built hp ha hb (List.finRange d)
  rw [List.length_finRange, ← List.sum_toFinset _ (List.nodup_finRange d),
    List.toFinset_finRange] at h
  exact h

/-- Code and a table of live register indices. -/
structure Bank (I : Type) where
  code : RatProg
  reg : I → ℕ

/-- Append a batch of scalar computations, without duplicating old gates. -/
def batch [DecidableEq I] (p : RatProg) (f : I → RatProg → RatProg) : List I → Bank I
  | [] => ⟨p, fun _ => 0⟩
  | i :: is =>
    let b := batch p f is
    let q := f i b.code
    ⟨q, fun j => if i = j then q.length - 1 else b.reg j⟩

structure Stored (p : RatProg) (b : Bank I) (u : I → ℚ) (k : ℕ) : Prop where
  extendsOld : Extends p b.code
  safe : Safe b.code
  length : b.code.length ≤ p.length + k
  entries : ∀ i, Holds b.code (b.reg i) (u i)

private theorem batch_partial [DecidableEq I] {p : RatProg} {f : I → RatProg → RatProg}
    {u : I → ℚ} {k : ℕ} (hp : Safe p)
    (hf : ∀ i q, Extends p q → Safe q → Built q (f i q) (u i) k) (is : List I) :
    let b := batch p f is
    Extends p b.code ∧ Safe b.code ∧ b.code.length ≤ p.length + is.length * k ∧
    ∀ i ∈ is, Holds b.code (b.reg i) (u i) := by
  induction is with
  | nil => exact ⟨.refl _, hp, by simp [batch], by simp⟩
  | cons i is ih =>
    obtain ⟨he, hs, hl, hv⟩ := ih
    have hi := hf i _ he hs
    refine ⟨he.trans hi.extendsOld, hi.safe, ?_, ?_⟩
    · simpa only [batch, List.length_cons, Nat.succ_mul, ← Nat.add_assoc] using
        hi.length.trans (Nat.add_le_add_right hl k)
    · intro j hj
      simp only [batch]
      split
      · rename_i hij
        subst j
        exact hi.holds
      · rename_i hij
        exact (hv j ((List.mem_cons.mp hj).resolve_left (Ne.symm hij))).extend hi.extendsOld

theorem batch_stored [DecidableEq I] {p : RatProg} {f : I → RatProg → RatProg}
    {u : I → ℚ} {k : ℕ} (hp : Safe p)
    (hf : ∀ i q, Extends p q → Safe q → Built q (f i q) (u i) k)
    (is : List I) (hall : ∀ i, i ∈ is) :
    Stored p (batch p f is) u (is.length * k) := by
  obtain ⟨he, hs, hl, hv⟩ := batch_partial hp hf is
  exact ⟨he, hs, hl, fun i => hv i (hall i)⟩

end Recurrence.Complexity.TermCircuit
