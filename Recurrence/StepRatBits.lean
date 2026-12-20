import Recurrence.RootBounds
import Recurrence.PhaseField
import Recurrence.Plateau
import Matveev.HeightBaseChange

/-!
# Rational rotation coordinates have linear bit length

The real part of the squared direction is the average of the two
quotients of a characteristic root and its conjugate. In a splitting
field, the relative logarithmic heights of both roots cost at most
the field degree times the input length. When the average is rational,
the base-change formula cancels the degree exactly.
-/

namespace Recurrence.Effective
open Complexity OrderFour Height
open scoped ComplexConjugate

/-- Pass from logarithmic height to the canonical rational encoding. -/
theorem ratBits_of_logHeight {a : ℚ} {B : ℕ} (ha : logHeight₁ a ≤ (B : ℝ)) :
    Input.ratBits a ≤ 8*B+7 := by
  have ht : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hb : (B : ℝ) < Real.log ((2:ℝ)^(2*B+1)) := by
    rw [Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) B)]
  rw [Rat.logHeight₁_eq_log_max] at ha
  have hp : 0 < max a.num.natAbs a.den := a.pos.trans_le (le_max_right _ _)
  have h : max a.num.natAbs a.den < 2^(2*B+1) := by
    have h' := (Real.log_lt_log_iff (Nat.cast_pos.mpr hp) (by positivity)).mp (ha.trans_lt hb)
    exact_mod_cast h'
  have h₁ := Plateau.digit_bound ((le_max_left _ _).trans_lt h)
  have h₂ := Plateau.digit_bound ((le_max_right _ _).trans_lt h)
  unfold Input.ratBits
  omega

variable {K : Type} [Field K] [NumberField K]

private theorem rat_height (a : ℚ) :
    logHeight₁ (algebraMap ℚ K a) = (Module.finrank ℚ K : ℝ) * logHeight₁ a := by
  simpa only [Module.finrank_self, Nat.cast_one, one_mul] using
    Matveev.HeightBaseChange.logHeight₁_ringHom' (algebraMap ℚ K) a

private theorem quotient_height (u v : K) :
    logHeight₁ (u/v) ≤ logHeight₁ u + logHeight₁ v := by
  rw [div_eq_mul_inv, ← logHeight₁_inv v]
  exact logHeight₁_mul_le _ _

private theorem average_height (u v : K) {L : ℕ}
    (hu : logHeight₁ u ≤ (Module.finrank ℚ K : ℝ) * L)
    (hv : logHeight₁ v ≤ (Module.finrank ℚ K : ℝ) * L) :
    logHeight₁ ((u/v + v/u) / 2) ≤ (Module.finrank ℚ K : ℝ) * (4*L+2) := by
  have h₂ : logHeight₁ (2 : K) = (Module.finrank ℚ K : ℝ) * Real.log 2 := by
    have h := rat_height (K := K) 2
    rw [map_ofNat, Rat.logHeight₁_eq_log_max,
      show max (2:ℚ).num.natAbs (2:ℚ).den = 2 by decide, Nat.cast_ofNat] at h
    exact h
  have ht : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs := logHeight₁_add_le (u/v) (v/u)
  rw [NumberField.totalWeight_eq_finrank] at hs
  have hD := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)) ht
  apply (quotient_height _ _).trans
  linarith only [hs, h₂, hD, hu, hv, quotient_height u v, quotient_height v u]

private theorem quotient_average (z : ℂ) :
    ((step z).re : ℂ) = (z / conj z + conj z / z) / 2 := by
  have h : step z = z / conj z := by
    by_cases h : z = 0
    · simp [h, step, direction]
    exact step_quotient h
  rw [← show step z + conj (step z) = z / conj z + conj z / z by
    rw [h, map_div₀, Complex.conj_conj]]
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]

private theorem lifted_root_height (x : Input) (σ : K →+* ℂ) (u : K)
    (hu : σ u ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    logHeight₁ u ≤ (Module.finrank ℚ K : ℝ) * x.encode.length := by
  apply rootHeight_all x
  rw [Polynomial.IsRoot.def]
  apply σ.injective
  rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map,
    RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
  exact Polynomial.isRoot_of_mem_roots hu

/-- The field-degree cancellation is independent of the order or minimality
of the input recurrence. The zero root is allowed. -/
theorem stepRatBits_all {x : Input} {z : ℂ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots)
    {a : ℚ} (ha : (a : ℝ) = (step z).re) :
    Input.ratBits a ≤ 32*(x.encode.length+1) := by
  obtain ⟨F, _, _, hc, hr⟩ := complex_root_field x.E.charPoly
  let u : F := ⟨z, hr z hz⟩
  let v : F := ⟨conj z, hc z u.property⟩
  let σ := F.val.toRingHom
  have hu : σ u = z := rfl
  have hv : σ v = conj z := rfl
  have hz' : conj z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots := by
    rw [← rational_conj_roots]
    exact Multiset.mem_map.mpr ⟨z,hz,rfl⟩
  have he : algebraMap ℚ F a = (u/v + v/u)/2 := by
    apply σ.injective
    rw [← RingHom.comp_apply, RingHom.ext_rat (σ.comp (algebraMap ℚ F)) (algebraMap ℚ ℂ),
      map_div₀, map_add, map_div₀, map_div₀, map_ofNat, hu, hv]
    change (a : ℂ) = _
    rw [← Complex.ofReal_ratCast, ha, quotient_average]
  have h := average_height u v (lifted_root_height x σ u hz) (lifted_root_height x σ v hz')
  rw [← he, rat_height] at h
  have hD : (0:ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h₁ : logHeight₁ a ≤ ((4*x.encode.length+2 : ℕ) : ℝ) := by
    push_cast
    exact le_of_mul_le_mul_left h hD
  exact (ratBits_of_logHeight h₁).trans (by omega)

theorem stepRatBits {x : Input} (_hd : x.E.order ≤ 4) {z : ℂ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots)
    {a : ℚ} (ha : (a : ℝ) = (step z).re) :
    Input.ratBits a ≤ 32*(x.encode.length+1) :=
  stepRatBits_all hz ha

end Recurrence.Effective
