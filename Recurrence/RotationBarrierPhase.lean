import Recurrence.RotationBarrierSample
import Recurrence.Effective

/-!
# A rational target that detects close returns

On the unit circle, raising to the q-th power multiplies chord distances
by at most q. A second-order estimate shows that the chosen rational phase
stays away from one after this operation. A hit in the target arc must
therefore spend at least a fixed amount of the drift of the q-th power.
-/

namespace Recurrence.RotationBarrier

/-- A unit power travels at most the sum of the individual chord lengths. -/
theorem power_chord {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z^n - 1‖ ≤ n * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show z^n*z - 1 = z^n - 1 + z^n*(z - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

theorem power_error {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(n:ℂ)*(z-1) - (z^n-1)‖ ≤ ((n:ℝ)*‖z-1‖)^2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ, show ((n:ℂ)+1)*(z-1) - (z^n*z-1) =
      ((n:ℂ)*(z-1) - (z^n-1)) - (z^n-1)*(z-1) by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Nat.cast_succ]
    refine (add_le_add ih (mul_le_mul_of_nonneg_right (power_chord hz n)
      (norm_nonneg _))).trans ?_
    nlinarith only [sq_nonneg ‖z-1‖]

theorem phase_unit (q : ℕ) : ‖phase q‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [phase, rotation, phaseRe, phaseIm]
  push_cast
  field_simp
  ring

private theorem phase_chord_sq (q : ℕ) :
    ((q:ℝ) * ‖phase q - 1‖)^2 = 4 * (q:ℝ)^2 / (16 * (q:ℝ)^2 + 1) := by
  rw [mul_pow, Complex.norm_sub_one_sq_eq_of_norm_eq_one (phase_unit q)]
  simp only [phase, rotation, phaseRe]
  push_cast
  field_simp
  ring

/-- The phase does not approach a q-th root of unity too closely. -/
theorem phase_power {q : ℕ} (hq : 0 < q) : 1/4 ≤ ‖phase q ^ q - 1‖ := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hl : 3/8 ≤ (q:ℝ) * ‖phase q - 1‖ := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [phase_chord_sq, le_div_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ hq' (n := 2)]
  have hu : ((q:ℝ) * ‖phase q - 1‖)^2 ≤ 1/4 := by
    rw [phase_chord_sq, div_le_iff₀ (by positivity)]
    linarith
  have he := power_error (phase_unit q) q
  have h := norm_sub_norm_le ((q:ℂ) * (phase q - 1)) (phase q ^ q - 1)
  rw [norm_mul, Complex.norm_natCast] at h
  linarith only [he, h, hl, hu]

/-- A hit has chord length less than 1/(8q), in a form avoiding division by q. -/
theorem hit_chord {q : ℕ} (hq : 0 < q) {w : ℂ} (hw : ‖w‖ = 1)
    (hh : (threshold q : ℝ) < w.re) : (q:ℝ) * ‖w-1‖ < 1/8 := by
  apply (sq_lt_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow, Complex.norm_sub_one_sq_eq_of_norm_eq_one hw]
  unfold threshold at hh
  push_cast at hh
  have h : 1 - w.re < 1 / (128*(q:ℝ)^2) := by linarith
  rw [lt_div_iff₀ (by positivity)] at h
  linarith only [h]

/-- For every hit, n times the return distance of z^q exceeds 1/8.
This implication holds even for periodic rotations. -/
theorem hit_obstruction {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ)
    (hh : (threshold q : ℝ) < (phase q * z^n).re) :
    1 < 8 * (n:ℝ) * ‖z^q-1‖ := by
  have hp := phase_unit q
  have hw : ‖phase q * z^n‖ = 1 := by rw [norm_mul, hp, norm_pow, hz, one_pow, one_mul]
  have h₁ := (power_chord hw q).trans_lt (hit_chord hq hw hh)
  have h₂ := power_chord (z := z^q) (by rw [norm_pow, hz, one_pow]) n
  have h₃ : ‖phase q ^ q - (phase q * z^n)^q‖ ≤ (n:ℝ) * ‖z^q-1‖ := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← mul_one (phase q ^ q), mul_assoc,
      one_mul, ← mul_sub, norm_mul, norm_pow, hp, one_pow, one_mul, norm_sub_rev]
    exact h₂
  have h₅ := norm_sub_norm_le (phase q ^ q - 1) ((phase q * z^n)^q - 1)
  rw [sub_sub_sub_cancel_right] at h₅
  linarith only [phase_power hq, h₁, h₃, h₅]

end Recurrence.RotationBarrier
