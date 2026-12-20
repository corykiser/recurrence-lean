import Recurrence.ParserGCD

/-!
# Parsing the recurrence format

The decoder accepts exactly the words of order at most four. The order is
checked before either vector is read. Naturals reject a redundant high zero
digit. Rationals reject negative zero, zero denominators and unreduced pairs.
Scanning charges one read per bit and counts the coprimality checks separately.
No cost for binary arithmetic or for a machine implementation is hidden in
these counters.
-/

namespace Recurrence.Complexity
namespace Parser

abbrev Bits := List Bool

structure Scan (α : Type) where
  answer : Option (α × Bits)
  reads : ℕ
  gcds : ℕ
  mods : ℕ

variable {α β : Type}

def ok (x : α) (r : Bits) : Scan α := ⟨some (x,r), 0, 0, 0⟩
def bad : Scan α := ⟨none, 0, 0, 0⟩

def Scan.charge (s : Scan α) (n : ℕ) : Scan α := { s with reads := n + s.reads }

def Scan.next (s : Scan α) (f : α → Bits → Scan β) : Scan β :=
  match s.answer with
  | none => ⟨none, s.reads, s.gcds, s.mods⟩
  | some (x,r) =>
    let y := f x r
    ⟨y.answer, s.reads + y.reads, s.gcds + y.gcds, s.mods + y.mods⟩

@[simp] theorem answer_charge (s : Scan α) (n : ℕ) : (s.charge n).answer = s.answer := rfl

theorem answer_next (s : Scan α) (f : α → Bits → Scan β) :
    (s.next f).answer = (s.answer.bind fun p => (f p.1 p.2).answer) := by
  cases h : s.answer with
  | none => simp [Scan.next, h]
  | some p => cases p; simp [Scan.next, h]

theorem next_some {s : Scan α} {f : α → Bits → Scan β} {y : β} {v : Bits}
    (h : (s.next f).answer = some (y,v)) :
    ∃ x r, s.answer = some (x,r) ∧ (f x r).answer = some (y,v) := by
  rw [answer_next, Option.bind_eq_some_iff] at h
  obtain ⟨⟨x,r⟩,ha,hb⟩ := h
  exact ⟨x,r,ha,hb⟩

/-- Bounded reads even on failure, and exact accounting on success. -/
def Budget (s : Scan α) (w : Bits) (k : ℕ) : Prop :=
  s.reads ≤ w.length ∧ s.gcds ≤ k ∧
  ∀ x r, s.answer = some (x,r) → s.reads + r.length = w.length

theorem Budget.next {s : Scan α} {w : Bits} {i j : ℕ} {f : α → Bits → Scan β}
    (hs : Budget s w i) (hf : ∀ x r, Budget (f x r) r j) :
    Budget (s.next f) w (i+j) := by
  obtain ⟨ha,hb,hc⟩ := hs
  unfold Budget Scan.next
  cases h : s.answer with
  | none => exact ⟨ha, by dsimp; omega, by simp⟩
  | some p =>
    obtain ⟨x,r⟩ := p
    have he := hc x r h
    obtain ⟨hu,hv,hw⟩ := hf x r
    dsimp only
    refine ⟨by omega, by omega, fun y u hy => ?_⟩
    rw [Nat.add_assoc, hw y u hy, he]

private theorem ok_budget (x : α) (w : Bits) (k : ℕ) : Budget (ok x w) w k := by
  simp [Budget, ok]

private theorem bad_budget (w : Bits) (k : ℕ) : Budget (bad : Scan α) w k := by
  simp [Budget, bad]

theorem Budget.charge {s : Scan α} {w v : Bits} {k n : ℕ}
    (h : Budget s w k) (hlen : v.length = n + w.length) :
    Budget (s.charge n) v k := by
  refine ⟨?_, h.2.1, fun x r hr => ?_⟩
  · rw [hlen]
    exact Nat.add_le_add_left h.1 n
  · change n + s.reads + r.length = _
    rw [Nat.add_assoc, h.2.2 x r hr, hlen]

def digit (b : Bool) (n : ℕ) (r : Bits) : Scan ℕ :=
  if n = 0 → b = true then ok (Nat.bit b n) r else bad

def natural : Bits → Scan ℕ
  | [] => bad
  | false :: w => (ok 0 w).charge 1
  | [true] => bad.charge 1
  | true :: b :: w => ((natural w).next (digit b)).charge 2

theorem natural_budget (w : Bits) : Budget (natural w) w 0 := by
  induction w using natural.induct with
  | case1 => exact bad_budget _ _
  | case2 w => exact (ok_budget _ _ _).charge (by simp [Nat.add_comm])
  | case3 => exact (bad_budget [] _).charge (by simp)
  | case4 b w ih =>
    rw [natural]
    apply Budget.charge (w := w) _ (by simp only [List.length_cons]; omega)
    apply Budget.next (j := 0) ih
    intro n r
    unfold digit
    split
    · exact ok_budget _ _ _
    · exact bad_budget _ _

private theorem code_zero : Input.natCode 0 = [false] := by
  unfold Input.natCode
  rw [show (0 : ℕ).bits = [] by simp]
  rfl

private theorem code_bit (n : ℕ) (b : Bool) (h : n = 0 → b = true) :
    Input.natCode (Nat.bit b n) = true :: b :: Input.natCode n := by
  unfold Input.natCode
  rw [Nat.bits_append_bit n b h]
  rfl

theorem natural_complete (n : ℕ) (r : Bits) :
    (natural (Input.natCode n ++ r)).answer = some (n,r) := by
  induction n using Nat.binaryRec' with
  | zero => rw [code_zero]; rfl
  | bit b n h ih =>
    rw [code_bit n b h, List.cons_append, List.cons_append, natural, answer_charge,
      answer_next, ih]
    change (digit b n r).answer = _
    rw [digit, ite_eq_left h]
    rfl

theorem natural_sound {w r : Bits} {n : ℕ} (h : (natural w).answer = some (n,r)) :
    Input.natCode n ++ r = w := by
  induction w using natural.induct generalizing n r with
  | case1 | case3 => cases h
  | case2 w =>
    change some (0,w) = some (n,r) at h
    cases h
    rw [code_zero]
    rfl
  | case4 b w ih =>
    rw [natural, answer_charge] at h
    obtain ⟨m,s,hm,h'⟩ := next_some h
    unfold digit at h'
    split at h'
    · rename_i hh
      change some (Nat.bit b m,s) = some (n,r) at h'
      cases h'
      rw [code_bit m b hh, List.cons_append, List.cons_append, ih hm]
    · cases h'

def signed (neg : Bool) (a : ℕ) : ℤ := if neg then -(a : ℤ) else a

def fraction (neg : Bool) (a d : ℕ) (w : Bits) : Scan ℚ :=
  let z := signed neg a
  let e := euclid z.natAbs d
  if h : decide (z < 0) = neg ∧ d ≠ 0 ∧ e.1 = 1 then
    ⟨some (Rat.mk' z d h.2.1 (euclid_coprime.mp h.2.2),w), 0, 1, e.2⟩
  else ⟨none, 0, 1, e.2⟩

/-- One coprimality charge for every complete pair, including invalid pairs. -/
def rational : Bits → Scan ℚ
  | [] => bad
  | neg :: w => ((natural w).next fun a s => (natural s).next (fraction neg a)).charge 1

theorem rational_budget (w : Bits) : Budget (rational w) w 1 := by
  cases w with
  | nil => exact bad_budget _ _
  | cons neg w =>
    rw [rational]
    apply Budget.charge (w := w) _ (by simp [Nat.add_comm])
    apply Budget.next (j := 1) (natural_budget _)
    intro a v
    apply Budget.next (j := 1) (natural_budget _)
    intro d r
    unfold fraction
    dsimp only
    split <;> simp [Budget]

private theorem fraction_complete (q : ℚ) (r : Bits) :
    (fraction (decide (q.num < 0)) q.num.natAbs q.den r).answer = some (q,r) := by
  have hz : signed (decide (q.num < 0)) q.num.natAbs = q.num := by
    unfold signed
    simp only [decide_eq_true_eq]
    split <;> omega
  simp only [fraction, hz]
  rw [dite_eq_left ⟨trivial,q.den_nz,euclid_coprime.mpr q.reduced⟩]

theorem rational_complete (q : ℚ) (r : Bits) :
    (rational (Input.ratCode q ++ r)).answer = some (q,r) := by
  rw [Input.ratCode, List.cons_append, List.append_assoc, rational, answer_charge,
    answer_next, natural_complete]
  change ((natural _).next (fraction _ _)).answer = _
  rw [answer_next, natural_complete]
  exact fraction_complete q r

theorem rational_sound {w r : Bits} {q : ℚ} (h : (rational w).answer = some (q,r)) :
    Input.ratCode q ++ r = w := by
  cases w with
  | nil => cases h
  | cons neg w =>
    rw [rational, answer_charge] at h
    obtain ⟨a,v,ha,h₁⟩ := next_some h
    obtain ⟨d,s,hd,h₂⟩ := next_some h₁
    unfold fraction at h₂
    dsimp only at h₂
    split at h₂
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h₂
      obtain ⟨rfl,rfl⟩ := h₂
      have hz : (signed neg a).natAbs = a := by cases neg <;> simp [signed]
      rw [Input.ratCode]
      dsimp only
      rw [hp.1, hz, List.cons_append, List.append_assoc, natural_sound hd, natural_sound ha]
    · cases h₂

/-- Read exactly n rational fields. No padding or default values are used. -/
def vector : (n : ℕ) → Bits → Scan (Fin n → ℚ)
  | 0, w => ok Fin.elim0 w
  | n+1, w =>
    (rational w).next fun a v => (vector n v).next fun xs r =>
      ok (Fin.cons a xs) r

theorem vector_budget (n : ℕ) (w : Bits) : Budget (vector n w) w n := by
  induction n generalizing w with
  | zero => exact ok_budget _ _ _
  | succ n ih =>
    rw [vector]
    refine (congrArg (fun k => Budget _ w k) (Nat.add_comm 1 n)).mp ?_
    apply Budget.next (rational_budget w)
    intro a v
    apply Budget.next (j := 0) (ih v)
    exact fun _ _ => ok_budget _ _ _

theorem vector_complete {n : ℕ} (a : Fin n → ℚ) (r : Bits) :
    (vector n ((List.ofFn a).flatMap Input.ratCode ++ r)).answer = some (a,r) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.flatMap_nil, List.nil_append, vector]
    exact congrArg (fun f => some (f,r)) (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons, List.append_assoc, vector, answer_next,
      rational_complete]
    simp only [Option.bind_some, answer_next, ih]
    rw [show (fun i : Fin n => a i.succ) = Fin.tail a by rfl, Fin.cons_self_tail]
    rfl

theorem vector_sound {n : ℕ} {a : Fin n → ℚ} {w r : Bits}
    (h : (vector n w).answer = some (a,r)) :
    (List.ofFn a).flatMap Input.ratCode ++ r = w := by
  induction n generalizing w r with
  | zero =>
    change some (Fin.elim0,w) = some (a,r) at h
    cases h
    simp
  | succ n ih =>
    rw [vector] at h
    obtain ⟨q,v,hq,h₁⟩ := next_some h
    obtain ⟨xs,s,hxs,h₂⟩ := next_some h₁
    simp only [ok, Option.some.injEq, Prod.mk.injEq] at h₂
    obtain ⟨rfl,rfl⟩ := h₂
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatMap_cons,
      List.append_assoc, ih hxs, rational_sound hq]

def body (n : ℕ) (v : Bits) : Scan Input :=
  if n ≤ 4 then
    (vector n v).next fun a s => (vector n s).next fun u r =>
      ok ⟨⟨n,a⟩,u⟩ r
  else bad

def input (w : Bits) : Scan Input := (natural w).next body

theorem input_budget (w : Bits) : Budget (input w) w 8 := by
  apply Budget.next (j := 8) (natural_budget w)
  intro n v
  rw [body]
  split
  · have h : Budget ((vector n v).next fun a s => (vector n s).next fun u r =>
        ok (Input.mk ⟨n,a⟩ u) r) v (n+n) := by
      apply Budget.next (vector_budget _ _)
      intro a s
      apply Budget.next (j := 0) (vector_budget _ _)
      exact fun _ _ => ok_budget _ _ _
    exact ⟨h.1,h.2.1.trans (by omega),h.2.2⟩
  · exact bad_budget _ _

theorem input_complete (x : Input) (r : Bits) (hx : x.E.order ≤ 4) :
    (input (x.encode ++ r)).answer = some (x,r) := by
  rcases x with ⟨⟨n,a⟩,u⟩
  change n ≤ 4 at hx
  simp only [Input.encode, List.append_assoc, input, answer_next, natural_complete,
    Option.bind_some, body, ite_eq_left hx, vector_complete, ok]

theorem input_sound {x : Input} {w r : Bits} (h : (input w).answer = some (x,r)) :
    x.encode ++ r = w ∧ x.E.order ≤ 4 := by
  obtain ⟨n,v,hn,h₁⟩ := next_some h
  rw [body] at h₁
  split at h₁
  · rename_i hle
    obtain ⟨a,s,ha,h₂⟩ := next_some h₁
    obtain ⟨u,t,hu,h₃⟩ := next_some h₂
    simp only [ok, Option.some.injEq, Prod.mk.injEq] at h₃
    obtain ⟨rfl,rfl⟩ := h₃
    refine ⟨?_,hle⟩
    simp only [Input.encode, List.append_assoc, vector_sound hu, vector_sound ha,
      natural_sound hn]
  · cases h₁

def finish (s : Scan α) : Option α :=
  match s.answer with
  | some (x,[]) => some x
  | _ => none

theorem finish_iff {s : Scan α} {x : α} :
    finish s = some x ↔ s.answer = some (x, []) := by
  cases h : s.answer with
  | none => simp [finish, h]
  | some p =>
    obtain ⟨a,r⟩ := p
    cases r <;> simp [finish, h]

def horizonFirst (w : Bits) : Scan (ℕ × Input) :=
  (natural w).next fun H v => (input v).next fun x r => ok (H,x) r

def horizonLast (w : Bits) : Scan (Input × ℕ) :=
  (input w).next fun x v => (natural v).next fun H r => ok (x,H) r

theorem horizonFirst_budget (w : Bits) : Budget (horizonFirst w) w 8 := by
  apply Budget.next (j := 8) (natural_budget w)
  intro H v
  apply Budget.next (j := 0) (input_budget v)
  exact fun _ _ => ok_budget _ _ _

theorem horizonLast_budget (w : Bits) : Budget (horizonLast w) w 8 := by
  apply Budget.next (j := 0) (input_budget w)
  intro x v
  apply Budget.next (j := 0) (natural_budget v)
  exact fun _ _ => ok_budget _ _ _

/-! ## Counting remainder operations -/

private theorem next_mods {s : Scan α} {f : α → Bits → Scan β}
    (hs : s.mods ≤ s.reads) (hf : ∀ x r, (f x r).mods ≤ (f x r).reads) :
    (s.next f).mods ≤ (s.next f).reads := by
  unfold Scan.next
  cases s.answer with
  | none => exact hs
  | some p => exact Nat.add_le_add hs (hf p.1 p.2)

theorem natural_mods (w : Bits) : (natural w).mods = 0 := by
  induction w using natural.induct with
  | case1 | case2 | case3 => rfl
  | case4 b w ih =>
    rw [natural]
    unfold Scan.charge Scan.next
    cases (natural w).answer with
    | none => exact ih
    | some p =>
      obtain ⟨n,r⟩ := p
      dsimp only
      unfold digit
      split <;> exact ih

private theorem fraction_mods (neg : Bool) (a d : ℕ) (w : Bits) :
    (fraction neg a d w).mods ≤ 2 * a.bits.length := by
  have he : (signed neg a).natAbs = a := by cases neg <;> simp [signed]
  have hb := euclid_cost (signed neg a).natAbs d
  rw [he] at hb
  unfold fraction
  dsimp only
  split <;> dsimp only <;> rw [he] <;> exact hb

theorem rational_mods (w : Bits) : (rational w).mods ≤ (rational w).reads := by
  cases w with
  | nil => exact le_refl _
  | cons neg w =>
    rw [rational]
    unfold Scan.charge Scan.next
    cases ha : (natural w).answer with
    | none => dsimp only; rw [natural_mods]; exact Nat.zero_le _
    | some p =>
      obtain ⟨a,v⟩ := p
      dsimp only
      cases hd : (natural v).answer with
      | none => dsimp only; rw [natural_mods, natural_mods]; exact Nat.zero_le _
      | some p =>
        obtain ⟨d,r⟩ := p
        have h₁ := (natural_budget w).2.2 _ _ ha
        have h₂ := congrArg List.length (natural_sound ha)
        rw [List.length_append, Input.natCode_length] at h₂
        have hb := fraction_mods neg a d r
        dsimp only
        rw [natural_mods, natural_mods]
        omega

theorem vector_mods (n : ℕ) (w : Bits) : (vector n w).mods ≤ (vector n w).reads := by
  induction n generalizing w with
  | zero => exact le_refl _
  | succ n ih =>
    rw [vector]
    apply next_mods (rational_mods _)
    intro a s
    apply next_mods (ih s)
    exact fun _ _ => le_refl _

theorem input_mods (w : Bits) : (input w).mods ≤ (input w).reads := by
  apply next_mods
  · rw [natural_mods]; exact Nat.zero_le _
  intro n v
  unfold body
  split
  · apply next_mods (vector_mods _ _)
    intro a s
    apply next_mods (vector_mods _ _)
    exact fun _ _ => le_refl _
  · exact le_refl _

theorem horizonFirst_mods (w : Bits) : (horizonFirst w).mods ≤ (horizonFirst w).reads := by
  apply next_mods
  · rw [natural_mods]; exact Nat.zero_le _
  intro H v
  apply next_mods (input_mods v)
  exact fun _ _ => le_refl _

theorem horizonLast_mods (w : Bits) : (horizonLast w).mods ≤ (horizonLast w).reads := by
  apply next_mods (input_mods w)
  intro x v
  apply next_mods
  · rw [natural_mods]; exact Nat.zero_le _
  exact fun _ _ => le_refl _

end Parser

open Recurrence.Complexity.Parser

/-- Decode a complete canonical input. Extra bits cause rejection. -/
def decode4 (w : List Bool) : Option Input := finish (input w)

theorem decode4_iff {w : List Bool} {x : Input} :
    decode4 w = some x ↔ x.encode = w ∧ x.E.order ≤ 4 := by
  rw [decode4, finish_iff]
  constructor
  · intro h
    simpa only [List.append_nil] using input_sound h
  · rintro ⟨rfl,hx⟩
    simpa only [List.append_nil] using input_complete x [] hx

theorem decode4_none_iff {w : List Bool} :
    decode4 w = none ↔ ¬ ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4 := by
  simp only [← decode4_iff]
  cases decode4 w <;> simp

/-- Prefix version. A binary horizon precedes the recurrence word. -/
def decodeHorizon4 (w : List Bool) : Option (ℕ × Input) := finish (horizonFirst w)

theorem decodeHorizon4_iff {w : List Bool} {H : ℕ} {x : Input} :
    decodeHorizon4 w = some (H,x) ↔ w = Input.natCode H ++ x.encode ∧ x.E.order ≤ 4 := by
  rw [decodeHorizon4, finish_iff]
  constructor
  · intro h
    obtain ⟨m,v,hm,h₁⟩ := next_some h
    obtain ⟨y,r,hy,h₂⟩ := next_some h₁
    simp only [ok, Option.some.injEq, Prod.mk.injEq] at h₂
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h₂
    obtain ⟨he,hx⟩ := input_sound hy
    rw [List.append_nil] at he
    exact ⟨by rw [he, natural_sound hm],hx⟩
  · rintro ⟨rfl,hx⟩
    have hi := input_complete x [] hx
    rw [List.append_nil] at hi
    simp only [horizonFirst, answer_next, natural_complete, Option.bind_some, hi, ok]

/-- Suffix version. The horizon follows the recurrence word as in the
intermediate tape used by the finite search. -/
def decodePack4 (w : List Bool) : Option (Input × ℕ) := finish (horizonLast w)

theorem decodePack4_iff {w : List Bool} {x : Input} {H : ℕ} :
    decodePack4 w = some (x,H) ↔ w = x.encode ++ Input.natCode H ∧ x.E.order ≤ 4 := by
  rw [decodePack4, finish_iff]
  constructor
  · intro h
    obtain ⟨y,v,hy,h₁⟩ := next_some h
    obtain ⟨m,r,hm,h₂⟩ := next_some h₁
    simp only [ok, Option.some.injEq, Prod.mk.injEq] at h₂
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h₂
    obtain ⟨he,hx⟩ := input_sound hy
    have hn := natural_sound hm
    rw [List.append_nil] at hn
    exact ⟨by rw [hn, he],hx⟩
  · rintro ⟨rfl,hx⟩
    have hn := natural_complete H []
    rw [List.append_nil] at hn
    simp only [horizonLast, answer_next, input_complete x _ hx, Option.bind_some, hn, ok]

theorem decode4_cost (w : List Bool) : (input w).reads ≤ w.length ∧ (input w).gcds ≤ 8 ∧
    ∀ x : Input, decode4 w = some x → (input w).reads = w.length := by
  obtain ⟨hr,hg,he⟩ := input_budget w
  exact ⟨hr,hg,fun x h => he x [] (finish_iff.mp h)⟩

/-- Each input bit is read at most once. Euclidean remainders are charged
separately, even for malformed inputs. -/
theorem decode4_reads_and_remainders (w : List Bool) :
    (input w).reads + (input w).mods ≤ 2 * w.length := by
  have h := (input_budget w).1
  have hm := input_mods w
  omega

end Recurrence.Complexity
