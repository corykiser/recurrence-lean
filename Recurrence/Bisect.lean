import Std

/-!
# Finding the first hit by bisection

The input oracle answers whether a prefix of a given **length** contains a hit.
A prefix of length `n` contains the indices `0, …, n-1`. The oracle need only be
correct on the requested horizon. The algorithm tracks a closed interval of
possible first indices, including the sentinel `H` for an empty answer.

The query trace counts prefix decisions. It is independent of any cost model
for how a particular oracle implements those decisions.
-/

namespace Recurrence.Bisect

/-- One trace entry per oracle call, in order. -/
def run (oracle : Nat → Bool) (lo hi : Nat) : Nat → Nat × List Nat
  | 0 => (lo, [])
  | k + 1 =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let tail := if oracle (mid + 1) then run oracle lo mid k
                  else run oracle (mid + 1) hi k
      (tail.1, (mid + 1) :: tail.2)
    else
      (lo, [])

/-- The bit length of the horizon, zero for the empty horizon. -/
def bits (H : Nat) : Nat := if H = 0 then 0 else H.log2 + 1

theorem lt_two_pow_bits (H : Nat) : H < 2 ^ bits H := by
  unfold bits
  split
  · subst H; decide
  · exact Nat.lt_log2_self

theorem bits_le_of_lt_two_pow {H k : Nat} (h : H < 2 ^ k) : bits H ≤ k := by
  unfold bits
  split
  · exact Nat.zero_le _
  · exact (Nat.log2_lt (by assumption)).2 h

/-- Return the least hit below `H`, or `none` when there is no such hit. -/
def first (oracle : Nat → Bool) (H : Nat) : Option Nat :=
  let i := (run oracle 0 H (bits H)).1
  if i < H then some i else none

/-- Prefix lengths queried by the execution of `first`. -/
def queries (oracle : Nat → Bool) (H : Nat) : List Nat :=
  (run oracle 0 H (bits H)).2

private theorem run_trace (oracle : Nat → Bool) (lo hi k : Nat) :
    (run oracle lo hi k).2.length ≤ k ∧
      ∀ j ∈ (run oracle lo hi k).2, lo < j ∧ j ≤ hi := by
  induction k generalizing lo hi with
  | zero => simp [run]
  | succ k ih =>
    rw [run]
    split
    · let mid := (lo + hi) / 2
      by_cases h : oracle (mid + 1) = true
      · have recBound := ih lo mid
        simp only [mid] at h recBound
        simp only [ite_eq_left h, List.length_cons, List.mem_cons]
        refine ⟨Nat.succ_le_succ recBound.1, ?_⟩
        rintro j (rfl | hj)
        · omega
        · have := recBound.2 j hj
          omega
      · have recBound := ih (mid + 1) hi
        simp only [mid] at h recBound
        simp only [ite_eq_right h, List.length_cons, List.mem_cons]
        refine ⟨Nat.succ_le_succ recBound.1, ?_⟩
        rintro j (rfl | hj)
        · omega
        · have := recBound.2 j hj
          omega
    · simp

/-- For any oracle, even an incorrect one, at most one query per horizon bit. -/
theorem queries_length_le (oracle : Nat → Bool) (H : Nat) :
    (queries oracle H).length ≤ bits H :=
  (run_trace oracle 0 H (bits H)).1

theorem queries_length_le_of_lt_two_pow (oracle : Nat → Bool) {H k : Nat}
    (h : H < 2 ^ k) : (queries oracle H).length ≤ k :=
  Nat.le_trans (queries_length_le oracle H) (bits_le_of_lt_two_pow h)

/-- Bisection makes no calls beyond the horizon, or on an empty prefix. -/
theorem query_in_range {oracle : Nat → Bool} {H n : Nat} (hn : n ∈ queries oracle H) :
    0 < n ∧ n ≤ H :=
  (run_trace oracle 0 H (bits H)).2 n hn

variable {P : Nat → Prop} {oracle : Nat → Bool} {H : Nat}

private def Located (P : Nat → Prop) (H i : Nat) : Prop :=
  i ≤ H ∧ (i < H → P i) ∧ ∀ j < i, ¬P j

private theorem closed {i : Nat} (bound : i ≤ H)
    (lower : ∀ j < i, ¬P j)
    (upper : i < H → ∃ j ≤ i, P j) :
    Located P H i := by
  refine ⟨bound, ?_, lower⟩
  intro hi
  obtain ⟨j, hji, hj⟩ := upper hi
  rcases Nat.eq_or_lt_of_le hji with rfl | hlt
  · exact hj
  · exact (lower j hlt hj).elim

private theorem run_correct
    (h : ∀ n ≤ H, oracle n = true ↔ ∃ i < n, P i)
    (lo hi k : Nat) (order : lo ≤ hi) (bound : hi ≤ H)
    (width : hi - lo < 2 ^ k)
    (lower : ∀ j < lo, ¬P j)
    (upper : hi < H → ∃ j ≤ hi, P j) :
    Located P H (run oracle lo hi k).1 := by
  induction k generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at width
    have e : lo = hi := by omega
    subst hi
    exact closed bound lower upper
  | succ k ih =>
    rw [Nat.pow_succ] at width
    rw [run]
    split
    · let mid := (lo + hi) / 2
      have w₁ : mid - lo < 2 ^ k := by omega
      have w₂ : hi - (mid + 1) < 2 ^ k := by omega
      have range₁ : lo ≤ mid := by omega
      have range₂ : mid + 1 ≤ hi := by omega
      have range₃ : mid ≤ H := by omega
      have horacle := h (mid + 1) (by omega)
      by_cases hit : oracle (mid + 1) = true
      · obtain ⟨x, hx, px⟩ := horacle.mp hit
        have r := ih lo mid range₁ range₃ w₁ lower (fun _ => ⟨x, Nat.le_of_lt_succ hx, px⟩)
        simp only [mid] at hit r
        simp only [ite_eq_left hit]
        exact r
      · have newLower : ∀ j < mid + 1, ¬P j := by
          intro j hj hp
          exact hit (horacle.mpr ⟨j, hj, hp⟩)
        have r := ih (mid + 1) hi range₂ bound w₂ newLower upper
        simp only [mid] at hit r
        simp only [ite_eq_right hit]
        exact r
    · have e : lo = hi := by omega
      subst hi
      exact closed bound lower upper

/-- Correctness under the sole hypothesis that all prefix queries are exact. -/
theorem first_spec (h : ∀ n ≤ H, oracle n = true ↔ ∃ i < n, P i) :
    match first oracle H with
    | none => ∀ i < H, ¬P i
    | some i => i < H ∧ P i ∧ ∀ j < i, ¬P j := by
  have r := run_correct h 0 H (bits H) (Nat.zero_le _) (Nat.le_refl _)
    (by simpa using lt_two_pow_bits H) (by simp) (by simp)
  obtain ⟨bound, pos, neg⟩ := r
  unfold first
  dsimp only
  by_cases hi : (run oracle 0 H (bits H)).1 < H
  · rw [ite_eq_left hi]
    exact ⟨hi, pos hi, neg⟩
  · rw [ite_eq_right hi]
    intro j hj
    exact neg j (by omega)

theorem first_eq_none_iff (h : ∀ n ≤ H, oracle n = true ↔ ∃ i < n, P i) :
    first oracle H = none ↔ ∀ i < H, ¬P i := by
  have r := first_spec h
  cases e : first oracle H with
  | none =>
    rw [e] at r
    exact ⟨fun _ => r, fun _ => rfl⟩
  | some j =>
    rw [e] at r
    exact ⟨by simp, fun no => (no j r.1 r.2.1).elim⟩

theorem first_eq_some_iff {i : Nat} (h : ∀ n ≤ H, oracle n = true ↔ ∃ i < n, P i) :
    first oracle H = some i ↔ i < H ∧ P i ∧ ∀ j < i, ¬P j := by
  have r := first_spec h
  constructor
  · intro e
    rw [e] at r
    exact r
  · rintro ⟨hi, pi, earlier⟩
    cases e : first oracle H with
    | none => exact ((first_eq_none_iff h).mp e i hi pi).elim
    | some j =>
      rw [e] at r
      obtain ⟨_, pj, before⟩ := r
      have h₁ : ¬ j < i := fun a => earlier j a pj
      have h₂ : ¬ i < j := fun a => before i a pi
      exact congrArg some (by omega)

end Recurrence.Bisect
