import Recurrence.CosineSample
import Recurrence.RotationBarrierPhase

/-!
# A rotation obstruction for rational cosines

The phase is allowed to have irrational imaginary part. Its scaled
distance from one is comparable to the absolute imaginary coordinate
of the rotation. After raising to the q-th power, the phase still lies
farther from one than any point in the target arc can travel.
-/

namespace Recurrence.CosineBarrier

variable {z : ℂ} {a : ℚ} {q : ℕ}

/-- Only the square of the imaginary coordinate enters the rational data. -/
theorem im_sq (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) : z.im^2 = (d a : ℝ) := by
  rw [← Complex.sq_norm_sub_sq_re, hz, one_pow, ← ha]
  simp [d]

theorem phase_unit (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q) :
    ‖phase z a q‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [phase, phaseRe, factor]
  push_cast
  rw [← im_sq hz ha]
  field_simp
  ring

theorem phase_chord_sq (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q) :
    ((q:ℝ) * ‖phase z a q - 1‖)^2 =
      4 * (q:ℝ)^2 * z.im^2 / ((4 * (q:ℝ))^2 + z.im^2) := by
  rw [mul_pow, Complex.norm_sub_one_sq_eq_of_norm_eq_one (phase_unit hz ha hq)]
  simp only [phase, phaseRe]
  push_cast
  rw [← im_sq hz ha]
  field_simp
  ring

/-- The phase remains separated after raising to the q-th power. -/
theorem phase_power (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q) :
    |z.im| / 4 ≤ ‖phase z a q ^ q - 1‖ := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hi : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq hz
  have hs : z.im^2 ≤ |z.im| := by nlinarith only [hi, abs_nonneg z.im, sq_abs z.im]
  have hl : 3/8 * |z.im| ≤ (q:ℝ) * ‖phase z a q - 1‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_abs, phase_chord_sq hz ha hq, le_div_iff₀ (by positivity)]
    have h : (3/8:ℝ)^2 * ((4 * (q:ℝ))^2 + z.im^2) ≤ 4 * (q:ℝ)^2 := by
      nlinarith only [hs.trans hi, one_le_pow₀ hq' (n := 2)]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg z.im)]
  have hu : ((q:ℝ) * ‖phase z a q - 1‖)^2 ≤ z.im^2 / 4 := by
    rw [phase_chord_sq hz ha hq, div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (z.im^2)]
  have he := RotationBarrier.power_error (phase_unit hz ha hq) q
  have h := norm_sub_norm_le ((q:ℂ) * (phase z a q - 1)) (phase z a q ^ q - 1)
  rw [norm_mul, Complex.norm_natCast] at h
  linarith only [he, h, hl, hu, hs]

/-- A hit lies in a chord of radius strictly below |Im z|/(8q). -/
theorem hit_chord (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    {w : ℂ} (hw : ‖w‖ = 1) (hh : (threshold a q : ℝ) < w.re) :
    (q:ℝ) * ‖w - 1‖ < |z.im| / 8 := by
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Complex.norm_sub_one_sq_eq_of_norm_eq_one hw, div_pow, sq_abs]
  unfold threshold at hh
  push_cast at hh
  rw [← im_sq hz ha] at hh
  have h : 1 - w.re < z.im^2 / (128 * (q:ℝ)^2) := by linarith
  rw [lt_div_iff₀ (by positivity)] at h
  linarith only [h]

/-- Every hit must accumulate enough drift of the q-th power to offset
the phase separation. This also applies to periodic rotations. -/
theorem hit_obstruction (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q) (n : ℕ)
    (hh : (threshold a q : ℝ) < (phase z a q * z^n).re) :
    |z.im| < 8 * (n:ℝ) * ‖z^q-1‖ := by
  have hp := phase_unit hz ha hq
  have hw : ‖phase z a q * z^n‖ = 1 := by rw [norm_mul, hp, norm_pow, hz, one_pow, one_mul]
  have h₁ := (RotationBarrier.power_chord hw q).trans_lt (hit_chord hz ha hq hw hh)
  have h₂ := RotationBarrier.power_chord (z := z^q) (by rw [norm_pow, hz, one_pow]) n
  have h₃ : ‖phase z a q ^ q - (phase z a q * z^n)^q‖ ≤ (n:ℝ) * ‖z^q-1‖ := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← mul_one (phase z a q ^ q), mul_assoc,
      one_mul, ← mul_sub, norm_mul, norm_pow, hp, one_pow, one_mul, norm_sub_rev]
    exact h₂
  have h₄ := norm_sub_norm_le (phase z a q ^ q - 1) ((phase z a q * z^n)^q - 1)
  rw [sub_sub_sub_cancel_right] at h₄
  linarith only [phase_power hz ha hq, h₁, h₃, h₄]

end Recurrence.CosineBarrier
