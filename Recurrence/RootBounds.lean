import Recurrence.RootHeight
import Recurrence.RootField
import Matveev.Liouville

/-!
# Dyadic bounds in terms of the literal input word

The logarithmic height is relative to the field. Its degree is already
accounted for in the height bound, so no extra degree factor is required
when passing to a single embedding.
-/
namespace Recurrence.Effective
open Height Complexity
open scoped ComplexConjugate

variable {K : Type*} [Field K] [NumberField K]

/-- A two-sided estimate for a nonzero embedded element. -/
theorem dyadic_of_height (σ : K →+* ℂ) (u : K) {b : ℕ}
    (hh : logHeight₁ u ≤ (b : ℝ)) (hu : σ u ≠ 0) :
    ‖σ u‖ ≤ (2:ℝ)^(2*b) ∧ 1 ≤ (2:ℝ)^(2*b) * ‖σ u‖ := by
  have hp := norm_pos_iff.mpr hu
  have ht : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hb : (b : ℝ) ≤ Real.log ((2:ℝ)^(2*b)) := by
    rw [Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) b)]
  constructor
  · exact (Real.log_le_log_iff hp (by positivity)).mp
      ((Matveev.log_norm_le_logHeight₁ σ u).trans (hh.trans hb))
  · apply (Real.log_le_log_iff zero_lt_one (by positivity)).mp
    rw [Real.log_one, Real.log_mul (by positivity) hp.ne']
    linarith [Matveev.neg_logHeight₁_le_log_norm σ u]

theorem root_pair_bounds (x : Input) (hd : x.E.order ≤ 4) {z : ℂ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (u v : K),
      Module.finrank ℚ K ≤ 16 ∧ σ u = z ∧ σ v = conj z ∧
      logHeight₁ u ≤ 16 * (x.encode.length : ℝ) ∧
      logHeight₁ v ≤ 16 * (x.encode.length : ℝ) := by
  obtain ⟨F,f,n,σ,u,v,hD,hu,hv,eu,ev⟩ := root_pair_field x hd hz
  have hd' : (Module.finrank ℚ F : ℝ) ≤ 16 := by exact_mod_cast hD
  have h := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) x.encode.length)
  exact ⟨F,f,n,σ,u,v,hD,eu,ev,
    (rootHeight_all x (Polynomial.isRoot_of_mem_roots hu)).trans h,
    (rootHeight_all x (Polynomial.isRoot_of_mem_roots hv)).trans h⟩

/-- Every nonreal characteristic root has an imaginary part bounded away
from zero, even when it is a repeated root. -/
theorem nonreal_bounds (x : Input) (hd : x.E.order ≤ 4) {z : ℂ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) (hi : z.im ≠ 0) :
    ‖z‖ ≤ (2:ℝ)^(64*x.encode.length + 33) ∧
    1 ≤ (2:ℝ)^(64*x.encode.length + 33) * |z.im| := by
  obtain ⟨F,f,n,σ,u,v,hD,eu,ev,hu,hv⟩ := root_pair_bounds x hd hz
  have hz0 : z ≠ 0 := by rintro rfl; exact hi rfl
  have hd' : (Module.finrank ℚ F : ℝ) ≤ 16 := by exact_mod_cast hD
  have hdif : logHeight₁ (u - v) ≤ ((32*x.encode.length + 16 : ℕ) : ℝ) := by
    have h := logHeight₁_sub_le u v
    rw [NumberField.totalWeight_eq_finrank] at h
    have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have h' := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ F)) ht
    push_cast
    linarith
  constructor
  · have h := (dyadic_of_height σ u (b := 16*x.encode.length)
      (by push_cast; exact hu) (eu.symm ▸ hz0)).1
    rw [eu] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have hn : ‖σ (u - v)‖ = 2 * |z.im| := by
      rw [map_sub, eu, ev, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h0 : σ (u - v) ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
    have h := (dyadic_of_height σ (u-v) hdif h0).2
    rw [hn, ← mul_assoc, ← pow_succ, show 2 * (32*x.encode.length + 16) + 1 =
      64*x.encode.length + 33 by omega] at h
    exact h

/-- Squaring the direction removes the need to adjoin a square root. -/
theorem step_quotient {z : ℂ} (hz : z ≠ 0) : OrderFour.step z = z / conj z := by
  rw [OrderFour.step, OrderFour.direction, div_pow, ← Complex.ofReal_pow,
    Complex.sq_norm, ← Complex.mul_conj, sq, mul_div_mul_left _ _ hz]

end Recurrence.Effective
