import Recurrence.MatrixDynamics
import Recurrence.ConcreteBounds

/-!
# Exact safety for rational linear systems of observed dimension at most four

The time bound is expressed in the bit length of the generated recurrence
input. For a certified projection this uses the reduced system. No bound
on the cost of finding a projection is assumed. The executable reference
decision can require an exceedingly long scan.
-/

namespace Recurrence.MatrixDynamics

open Complexity Effective Matrix

variable {d k : ℕ}

/-- Exclusive upper bound on the first negative observation. -/
def horizon (A : Mat d d) (v w : Vec d) : ℕ :=
  2 ^ (indexConstant * ((input A v w).encode.length + 1) ^ 2)

/-- A safety violation always has a witness below the finite horizon. -/
theorem unsafe_witness (A : Mat d d) (v w : Vec d) (hd : d ≤ 4)
    (h : ∃ n, observed A v w n < 0) :
    ∃ n < horizon A v w, observed A v w n < 0 := by
  rw [← input_seq] at h ⊢
  exact quadraticWitness4 (input A v w) hd h

theorem safe_iff_bounded (A : Mat d d) (v w : Vec d) (hd : d ≤ 4) :
    (∀ n, 0 ≤ observed A v w n) ↔
      ∀ n < horizon A v w, 0 ≤ observed A v w n := by
  refine ⟨fun h n _ => h n, fun h n => ?_⟩
  by_contra! hn
  obtain ⟨i, hi, hi'⟩ := unsafe_witness A v w hd ⟨n, hn⟩
  exact (h i hi).not_gt hi'

/-- Return the least time with a negative observation, or none if all observations are nonnegative. -/
def firstUnsafe (A : Mat d d) (v w : Vec d) (_hd : d ≤ 4) : Option ℕ :=
  firstNegative4 (input A v w)

theorem firstUnsafe_spec (A : Mat d d) (v w : Vec d) (hd : d ≤ 4) :
    match firstUnsafe A v w hd with
    | none => ∀ n, 0 ≤ observed A v w n
    | some i => i < horizon A v w ∧ observed A v w i < 0 ∧
        ∀ j < i, 0 ≤ observed A v w j := by
  have h : FirstSpec (input A v w) (firstUnsafe A v w hd) :=
    firstNegative4_spec _ hd
  cases he : firstUnsafe A v w hd with
  | none =>
    rw [he, FirstSpec, input_seq] at h
    exact h
  | some i =>
    rw [he, FirstSpec, input_seq] at h
    obtain ⟨j, hj, hj'⟩ := unsafe_witness A v w hd ⟨i, h.1⟩
    exact ⟨lt_of_le_of_lt (le_of_not_gt fun hij => (h.2 j hij).not_gt hj') hj, h⟩

/-- Executable reference decision for universal nonnegativity. -/
def decideSafe (A : Mat d d) (v w : Vec d) (hd : d ≤ 4) : Bool :=
  (firstUnsafe A v w hd).isNone

theorem decideSafe_spec (A : Mat d d) (v w : Vec d) (hd : d ≤ 4) :
    decideSafe A v w hd = true ↔ ∀ n, 0 ≤ observed A v w n := by
  have h := (firstNegative4_spec (input A v w) hd).none_iff
  rw [input_seq] at h
  simpa only [decideSafe, firstUnsafe, Option.isNone_iff_eq_none] using h

/-- The projected input determines the horizon regardless of ambient dimension. -/
theorem projected_safe_iff_bounded {A : Mat d d} {B : Mat k k} {P : Mat k d}
    (v : Vec d) {w : Vec d} {q : Vec k} (hP : P * A = B * P) (hw : w = q ᵥ* P)
    (hk : k ≤ 4) :
    (∀ n, 0 ≤ observed A v w n) ↔
      ∀ n < horizon B (P *ᵥ v) q, 0 ≤ observed A v w n := by
  rw [← projected_seq v hP hw, input_seq]
  exact safe_iff_bounded _ _ _ hk

/-- A supplied projection and readout give a decision on the full system. -/
theorem projected_decideSafe_spec {A : Mat d d} {B : Mat k k} {P : Mat k d}
    (v : Vec d) {w : Vec d} {q : Vec k} (hP : P * A = B * P) (hw : w = q ᵥ* P)
    (hk : k ≤ 4) :
    decideSafe B (P *ᵥ v) q hk = true ↔ ∀ n, 0 ≤ observed A v w n := by
  rw [← projected_seq v hP hw, input_seq]
  exact decideSafe_spec _ _ _ hk

/-- Validate a candidate compression before running the reduced decision.
None indicates an invalid certificate or an unsupported reduced dimension. -/
def checkProjection (A : Mat d d) (v w : Vec d) (P : Mat k d) (B : Mat k k) (q : Vec k) :
    Option Bool :=
  if h : k ≤ 4 ∧ P * A = B * P ∧ w = q ᵥ* P then some (decideSafe B (P *ᵥ v) q h.1)
  else none

theorem checkProjection_spec (A : Mat d d) (v w : Vec d) (P : Mat k d) (B : Mat k k)
    (q : Vec k) (b : Bool) :
    checkProjection A v w P B q = some b ↔
      k ≤ 4 ∧ P * A = B * P ∧ w = q ᵥ* P ∧
        (b = true ↔ ∀ n, 0 ≤ observed A v w n) := by
  unfold checkProjection
  split
  · rename_i h
    have hs := projected_decideSafe_spec v h.2.1 h.2.2 h.1
    rw [Option.some.injEq]
    refine ⟨fun he => ⟨h.1, h.2.1, h.2.2, he ▸ hs⟩, fun he => ?_⟩
    exact Bool.eq_iff_iff.mpr (hs.trans he.2.2.2.symm)
  · rename_i h
    exact ⟨by simp, fun he => (h ⟨he.1, he.2.1, he.2.2.1⟩).elim⟩

end Recurrence.MatrixDynamics
