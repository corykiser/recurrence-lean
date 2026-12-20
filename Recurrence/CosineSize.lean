import Recurrence.CosinePhase
import Recurrence.RotationSize

/-!
# Bit estimates for the rational-cosine sample

The three initial values are rational expressions in the cosine and
the test exponent. The square of the imaginary coordinate has a
denominator controlled by the cosine alone. Its positive numerator gives
a lower bound for the imaginary coordinate of a nonperiodic rotation.
-/

namespace Recurrence.CosineBarrier

open Complexity
open RotationBarrier (SmallRat)

def paramBits (a : ℚ) (q : ℕ) : ℕ :=
  Input.ratBits a + q.bits.length + 1

private theorem one : SmallRat 1 1 := by unfold SmallRat; decide
private theorem two : SmallRat 2 2 := by unfold SmallRat; decide
private theorem four : SmallRat 4 3 := by unfold SmallRat; decide
private theorem eight : SmallRat 8 4 := by unfold SmallRat; decide
private theorem large : SmallRat 128 8 := by unfold SmallRat; decide

private theorem lengths (a : ℚ) (q : ℕ) :
    (sample a q).encode.length =
      5 + (Input.ratBits 1 + (Input.ratBits (-(2*a+1)) + (Input.ratBits (2*a+1) + 0)) +
        (Input.ratBits (threshold a q - phaseRe a q) +
        (Input.ratBits (threshold a q - (phaseRe a q * a - factor a q * d a)) +
        (Input.ratBits (threshold a q - (phaseRe a q * (a*a-d a) -
          factor a q * (2*a*d a))) + 0)))) := by
  rw [Input.encode_length]
  change 2*(3:ℕ).bits.length+1 +
    (((List.ofFn (fun i : Fin 3 => (RotationBarrier.rule a).coeffs i)).map Input.ratBits).sum +
      ((List.ofFn (start a q)).map Input.ratBits).sum) = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  rfl

/-- The reduced rational encoding has size linear in the joint input length. -/
theorem sample_size (a : ℚ) (q : ℕ) :
    (sample a q).encode.length+1 ≤ 1024 * paramBits a q := by
  have ha := SmallRat.init a
  have hq := SmallRat.ofNat q
  have hd := one.sub ha.square
  have hs := (four.mul hq).square
  have hr := (hs.sub hd).div (hs.add hd)
  have hi := (eight.mul hq).div (hs.add hd)
  have ht := one.sub (hd.div (large.mul hq.square))
  have hc := (two.mul ha).add one
  have e₀ := one.code
  have e₁ := hc.neg.code
  have e₂ := hc.code
  have h₀ := (ht.sub hr).code
  have h₁ := (ht.sub ((hr.mul ha).sub (hi.mul hd))).code
  have h₂ := (ht.sub ((hr.mul ((ha.mul ha).sub hd)).sub (hi.mul ((two.mul ha).mul hd)))).code
  rw [lengths]
  unfold paramBits threshold phaseRe factor d
  omega

/-- A positive rational number is at least the reciprocal of its denominator. -/
private theorem positive_den {r : ℚ} (h : 0 < r) : 1 ≤ (r.den : ℝ) * (r : ℝ) := by
  have h' : (1:ℚ) ≤ (r.num:ℚ) := by
    exact_mod_cast (show (1:ℤ) ≤ r.num from Rat.num_pos.mpr h)
  have hr : (0:ℚ) < r.den := by exact_mod_cast r.pos
  have he : (r.den : ℚ) * r = (r.num : ℚ) := by
    conv_lhs => rhs; rw [← Rat.num_div_den r]
    exact mul_div_cancel₀ _ hr.ne'
  exact_mod_cast h'.trans_eq he.symm

/-- This estimate also covers every nonreal periodic point. -/
theorem im_lower_of_nonreal {z : ℂ} {a : ℚ} (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re)
    (hne : z.im ≠ 0) : 1 ≤ (2:ℝ)^(4 * Input.ratBits a) * |z.im| := by
  have hpos : 0 < (d a : ℝ) := by
    rw [← im_sq hz ha]
    exact sq_pos_of_ne_zero hne
  have hden := positive_den (r := d a) (by exact_mod_cast hpos)
  have hbit : (d a).den ≤ 2^(4 * Input.ratBits a) := by
    apply (one.sub (SmallRat.init a).square).2.le.trans
    exact Nat.pow_le_pow_right (by decide) (by unfold Input.ratBits; omega)
  have hden' : ((d a).den : ℝ) ≤ 2^(4 * Input.ratBits a) := by exact_mod_cast hbit
  have him : (d a : ℝ) ≤ |z.im| := by
    rw [← im_sq hz ha, ← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm z).trans_eq hz)
  exact hden.trans (mul_le_mul hden' him hpos.le (by positivity))

theorem im_lower {z : ℂ} {a : ℚ} (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re)
    (hnt : ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    1 ≤ (2:ℝ)^(4 * Input.ratBits a) * |z.im| := by
  apply im_lower_of_nonreal hz ha
  intro h
  apply hnt 2 (by decide)
  calc
    z ^ 2 = z * (starRingEnd ℂ) z := by rw [sq, Complex.conj_eq_iff_im.mpr h]
    _ = 1 := by rw [Complex.mul_conj', hz]; norm_num

end Recurrence.CosineBarrier
