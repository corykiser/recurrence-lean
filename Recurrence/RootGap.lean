import Recurrence.RootBounds
import Recurrence.Uniform

/-!
# A uniform finite witness on the exceptional branch

No spectral size assumptions are needed on this branch. The order-four
classification rules out every real root and the input word pays for the
separation of each remaining root from its conjugate.
-/
namespace Recurrence.Effective
open Complexity OrderFour

theorem nonreal_direction_gap (x : Input) (hd : x.E.order ≤ 4) {z : ℂ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) (hi : z.im ≠ 0) :
    1 ≤ (2:ℝ)^(256*(x.encode.length+1)) * (1 - (direction z).re) := by
  obtain ⟨hu,hl⟩ := nonreal_bounds x hd hz hi
  have hz0 : z ≠ 0 := by rintro rfl; exact hi rfl
  have hre := (Complex.re_le_norm (direction z)).trans_eq (direction_unit hz0)
  exact (gap_of_imaginary hu hl).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (sub_nonneg.mpr hre))

theorem exceptional_gap (x : Input) (hd : x.E.order ≤ 4) (ha : ¬ Admissible x)
    (z : ℂ) (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    1 ≤ (2:ℝ)^(256*(x.encode.length+1)) * (1 - (direction z).re) := by
  apply nonreal_direction_gap x hd hz
  intro hi
  have hr : (z.re : ℂ) ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)).symm ▸ hz
  exact ha (.inl (rational_roots_shape x.E.charPoly ((charPoly_degree_le x.E).trans hd) hr))

theorem linearGap4 : LinearGap4 := ⟨256, exceptional_gap⟩

/-- Every rejected input has a negative term whose index needs at most
260 times the input length plus 260 binary digits. -/
theorem exceptional_witness (x : Input) (hd : x.E.order ≤ 4) (ha : ¬ Admissible x) :
    ∃ i < 2^(260*(x.encode.length+1)), x.seq i < 0 := by
  obtain ⟨i,hi,hn⟩ := Early.nonadmissible_negative x hd ha _ (exceptional_gap x hd ha)
  refine ⟨i,hi.trans_le ?_,hn⟩
  have hp : 0 < 2^(256*(x.encode.length+1)) := by positivity
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 256*(x.encode.length+1)+4 ≤ 260*(x.encode.length+1) by omega))
  rw [pow_add, show (2:ℕ)^4 = 16 by decide]
  omega

/-- Only the admitted branch still needs a uniform estimate. -/
theorem LinearSpectra4.all (hs : LinearSpectra4) :
    ∃ C : ℕ, ∀ x : Input, x.E.order ≤ 4 → (∃ i, x.seq i < 0) →
      ∃ i < 2^(C*(x.encode.length+1)^2), x.seq i < 0 :=
  all_witnesses hs linearGap4

end Recurrence.Effective
