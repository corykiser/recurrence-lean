import Recurrence.Early
import Recurrence.Quadratic

/-!
# Combining the two spectral branches

The directional separation hypothesis is only used to locate a witness on
the rejected branch. The decision reduction needs no witness there.
-/
namespace Recurrence.Effective
open Complexity OrderFour

/-- Two ordinary dyadic bounds imply the directional hypothesis for a root.
The degree of the input polynomial does not occur in this inequality. -/
theorem gap_of_imaginary {z : ℂ} {b : ℕ} (hu : ‖z‖ ≤ (2:ℝ)^b)
    (hl : 1 ≤ (2:ℝ)^b * |z.im|) :
    1 ≤ (2:ℝ)^(4*b+1) * (1 - (direction z).re) := by
  have hz : z ≠ 0 := by intro h; norm_num [h] at hl
  have hnorm := norm_pos_iff.mpr hz
  have h : 1 ≤ (2:ℝ)^(b+b) * |(direction z).im| := by
    rw [direction, Complex.div_ofReal_im, abs_div, abs_of_pos hnorm, ← mul_div_assoc,
      le_div_iff₀ hnorm, one_mul, pow_add, mul_assoc]
    exact hu.trans (le_mul_of_one_le_right (by positivity) hl)
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
  rw [one_pow, mul_pow, sq_abs] at hs
  have hr := Complex.sq_norm_sub_sq_re (direction z)
  rw [direction_unit hz] at hr
  have hg : (direction z).im ^ 2 ≤ 2 * (1 - (direction z).re) := by
    nlinarith [sq_nonneg (1 - (direction z).re)]
  refine hs.trans ((mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans_eq ?_)
  rw [← pow_mul, show 4*b+1 = (b+b)*2+1 by omega, pow_succ, mul_assoc]

def LinearGap4 : Prop :=
  ∃ B : ℕ, ∀ x : Input, x.E.order ≤ 4 → ¬ Admissible x →
    ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots,
      1 ≤ (2 : ℝ)^(B*(x.encode.length+1)) * (1 - (direction z).re)

theorem LinearSpectra4.small (h : LinearSpectra4) : SmallSpectra4 := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+1, fun x hd ha hz => ?_⟩
  obtain ⟨M,e,o,hm,hr,he,ho⟩ := hc x hd ha hz
  refine ⟨M,e,o,hm.trans ?_,hr,he,ho⟩
  rw [pow_succ]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by omega) C)) (by omega)

/-- This needs no angular estimate on rejected inputs. -/
theorem orderFour_of_linear (h : LinearSpectra4) (hp : InPPosSLP Prefix4) :
    OrderFourPositivityInPPosSLP :=
  orderFour_of_spectralData h.small hp

private theorem exceptional_bound (A B L : ℕ) :
    4 + 8 * 2^(B*(L+1)) ≤ 2^((A+B+4)*(L+1)^2) := by
  have h₀ : 0 < 2^(B*(L+1)) := by positivity
  have h₁ : B*(L+1) ≤ B*(L+1)^2 :=
    Nat.mul_le_mul_left B (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have h₂ : 1 ≤ (L+1)^2 := one_le_pow₀ (by omega)
  have h₃ : B*(L+1)+4 ≤ (A+B+4)*(L+1)^2 := by
    rw [Nat.add_mul, Nat.add_mul]
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h₃)
  rw [pow_add, show (2:ℕ)^4 = 16 by decide]
  omega

/-- With both size estimates, every order-four input admitting a violation
admits one whose ordinary binary index has a quadratic number of bits. -/
theorem all_witnesses (hs : LinearSpectra4) (hg : LinearGap4) :
    ∃ C : ℕ, ∀ x : Input, x.E.order ≤ 4 → (∃ i, x.seq i < 0) →
      ∃ i < 2^(C*(x.encode.length+1)^2), x.seq i < 0 := by
  obtain ⟨A, ha⟩ := hs.quadratic
  obtain ⟨B, hb⟩ := hg
  refine ⟨A+B+4, fun x hd hn => ?_⟩
  by_cases h : Admissible x
  · obtain ⟨i, hi, hi'⟩ := ha x hd h hn
    refine ⟨i, hi.trans_le ?_, hi'⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨i, hi, hi'⟩ := Early.nonadmissible_negative x hd h _ (hb x hd h)
    exact ⟨i, hi.trans_le (exceptional_bound A B _), hi'⟩

end Recurrence.Effective
