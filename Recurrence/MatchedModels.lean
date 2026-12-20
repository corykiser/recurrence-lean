import Recurrence.MatchedModelSpec
import Recurrence.MatchedRoots
import Recurrence.StepRatBits

/-!
# The only required directions have rational real part

A positive limit identifies a root of matching modulus. Algebraic
rigidity then reduces separation to a rational cosine of linear bit size.
-/

namespace Recurrence.Effective
open FromRecurrence OrderFour Complexity

theorem HasRealMatch.matches {x : Input} {m : Model} (h : HasRealMatch x m) : Matches x m := by
  intro hb ℓ hpos _ hl
  apply h hb ℓ hpos.ne'
  apply tends_of_finite_limit _ hl
  unfold spectralConstant
  positivity

theorem matchedModels4 : HasMatchedModels4 := by
  intro x hd ha hx
  obtain ⟨e,o,hr,he,ho,me,mo⟩ := arithmetic_models_supported x hd ha hx
  exact ⟨e,o,hr,he,ho,me.matches,mo.matches⟩

theorem phase_coordinate {x : Input} (hd : x.E.order ≤ 4)
    {z : ℂ} (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) (hi : z.im ≠ 0)
    (hnt : ∀ p : ℕ, 0 < p → step z ^ p ≠ 1)
    {r : ℝ} (hr : (r:ℂ) ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots)
    (he : ‖z‖ = |r|) :
    ‖step z‖ = 1 ∧ ∃ a : ℚ, (a:ℝ) = (step z).re ∧
      Input.ratBits a ≤ 32*(x.encode.length+1) := by
  have hz0 : z ≠ 0 := by rintro rfl; exact hi rfl
  have hr0 : r ≠ 0 := abs_ne_zero.mp (he ▸ (norm_ne_zero_iff.mpr hz0) : |r| ≠ 0)
  obtain ⟨a,ha⟩ := (matched_roots x hd hz hi hr hr0 he hnt).2
  exact ⟨(phase_units one_ne_zero hz0 0).2,a,ha,stepRatBits hd hz ha⟩

end Recurrence.Effective
