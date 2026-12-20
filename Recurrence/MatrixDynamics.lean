import Recurrence.Input
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Rational matrix dynamics as recurrence inputs

The observed scalar at time n is the dot product of w with Aⁿv. The
input stores the first d observations and the negatives of the lower
coefficients of the characteristic polynomial. Signed principal minors
make the coefficient computation executable over the rationals. The
proof uses Cayley–Hamilton and also covers dimension zero.

Two exact changes of dimension are included. The observation can factor
through a projection, or the initial vector can belong to an invariant
image. Neither construction requires an inverse or a spectral assumption.
-/

namespace Recurrence.MatrixDynamics

open Complexity Matrix Polynomial

abbrev Vec (d : ℕ) := Fin d → ℚ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ

variable {d k : ℕ}

/-- Observation of the state obtained after exactly n steps. -/
def observed (A : Mat d d) (v w : Vec d) (n : ℕ) : ℚ :=
  w ⬝ᵥ ((A ^ n) *ᵥ v)

/-- Coefficient of degree i, evaluated as a signed sum of principal minors. -/
def charCoeff (A : Mat d d) (i : Fin d) : ℚ :=
  (-1) ^ (d - i.val) * ∑ s ∈ Finset.univ.powersetCard (d - i.val),
    (A.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det

theorem charCoeff_eq (A : Mat d d) (i : Fin d) :
    charCoeff A i = A.charpoly.coeff i.val := by
  have h := A.charpoly_coeff_eq_sum_minors (d - i.val) (by simp)
  rw [Fintype.card_fin, Nat.sub_sub_self i.isLt.le] at h
  exact h.symm

/-- The order is the matrix dimension, even for a nonminimal realization. -/
def recurrence (A : Mat d d) : LinearRecurrence ℚ :=
  ⟨d, fun i => -charCoeff A i⟩

theorem recurrence_charpoly (A : Mat d d) :
    (recurrence A).charPoly = A.charpoly := by
  have h := A.charpoly_monic.as_sum
  rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range] at h
  apply Eq.trans _ h.symm
  change monomial d (1 : ℚ) - ∑ i : Fin d, monomial i.val (-charCoeff A i) = _
  simp only [charCoeff_eq, ← C_mul_X_pow_eq_monomial, map_one, one_mul, map_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add]

/-- A matrix identity that underlies all observations of this system. -/
theorem power_recurrence (A : Mat d d) :
    A ^ d = ∑ i : Fin d, (recurrence A).coeffs i • A ^ i.val := by
  have h := A.aeval_self_charpoly
  rw [← recurrence_charpoly, LinearRecurrence.charPoly, map_sub, map_sum,
    sub_eq_zero, aeval_monomial, map_one, one_mul] at h
  simpa only [aeval_monomial, ← Algebra.smul_def] using! h

theorem observed_solves (A : Mat d d) (v w : Vec d) :
    (recurrence A).IsSolution (observed A v w) := by
  intro n
  change w ⬝ᵥ ((A ^ (n+d)) *ᵥ v) =
    ∑ i : Fin d, (recurrence A).coeffs i * (w ⬝ᵥ ((A ^ (n+i.val)) *ᵥ v))
  rw [pow_add, power_recurrence, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec,
    Matrix.mulVec_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      Matrix.mulVec_mulVec, pow_add]

/-- Executable finite recurrence data for the entire observation sequence. -/
def input (A : Mat d d) (v w : Vec d) : Input :=
  ⟨recurrence A, fun i => observed A v w i.val⟩

@[simp] theorem input_order (A : Mat d d) (v w : Vec d) :
    (input A v w).E.order = d := rfl

theorem input_seq (A : Mat d d) (v w : Vec d) :
    (input A v w).seq = observed A v w :=
  Input.seq_mk (recurrence A) (observed_solves A v w)

/-- The rectangular intertwining equation propagates to every power. -/
theorem intertwine_pow {A : Mat d d} {B : Mat k k} {P : Mat k d}
    (h : P * A = B * P) (n : ℕ) : P * A ^ n = B ^ n * P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_succ]

/-- If the readout factors through P, only the projected dynamics matter. -/
theorem projected_seq {A : Mat d d} {B : Mat k k} {P : Mat k d}
    (v : Vec d) {w : Vec d} {q : Vec k} (hP : P * A = B * P) (hw : w = q ᵥ* P) :
    (input B (P *ᵥ v) q).seq = observed A v w := by
  rw [input_seq, hw]
  funext n
  unfold observed
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, intertwine_pow hP]

/-- An invariant image can compress the initial state instead of the readout.
This orientation is useful for rewards that are constant on state blocks. -/
theorem invariant_seq {A : Mat d d} {B : Mat k k} {P : Mat d k}
    {v : Vec d} (w : Vec d) {u : Vec k} (hP : A * P = P * B) (hv : v = P *ᵥ u) :
    (input B u (w ᵥ* P)).seq = observed A v w := by
  rw [input_seq, hv]
  funext n
  unfold observed
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    intertwine_pow hP.symm]

end Recurrence.MatrixDynamics
