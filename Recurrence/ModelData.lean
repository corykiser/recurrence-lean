import Recurrence.RawModes
import Recurrence.FromRecurrence

/-!
# Arithmetic description of a parity model

This tracks how each quantity arises from rational input data. The
rotating case records an actual characteristic root and the extracted
amplitude. Only their two moduli may be adjoined.
-/
namespace Recurrence.Effective
open Complexity FromRecurrence RealModes OrderFour

inductive ModelData (x : Input) (d : ℕ) (m : Model) : Prop where
  | real (hb : m.b = 0) (r : RawModes x {0,0} d (evaluate m.a))
  | pair {z c : ℂ} {a : ℕ} (ha : a ≤ 1)
      (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots)
      (hz0 : z ≠ 0) (hc0 : c ≠ 0) (hc : ExprBound x ∅ d c)
      (hb : m.b = 1) (hα : m.α = -Tail.turns (step z))
      (hβ : m.β = Tail.turns (offset c z a))
      (r : RawModes x {z,c} d (evaluate m.a))

theorem pair_sign {x : Input} {f : ℕ → ℝ} {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0)
    (he : ∀ n, (x.seq (n+x.E.order) : ℝ) = f n + pair c z n)
    (a : ℕ) (ms : List Mode)
    (hm : ∀ k, evaluate ms k = f (2*k+a) / (2 * ‖c‖ * ‖z‖^(2*k+a))) (k : ℕ) :
    x.seq (2*k+a+x.E.order) < 0 ↔
      (Model.mk ms 1 (-Tail.turns (step z)) (Tail.turns (offset c z a)) (.inr rfl)).eval k < 0 := by
  have hs : x.seq (2*k+a+x.E.order) < 0 ↔ f (2*k+a) + pair c z (2*k+a) < 0 := by
    rw [← he]
    exact_mod_cast Iff.rfl
  have hpos : 0 < 2 * ‖c‖ * ‖z‖ ^ (2*k+a) :=
    mul_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hc)) (pow_pos (norm_pos_iff.mpr hz) _)
  obtain ⟨ho,hw⟩ := phase_units hc hz a
  change _ ↔ evaluate ms k - 1 * Tail.wave
    (Tail.turns (offset c z a) - k * (-Tail.turns (step z))) < 0
  rw [hs, ← Tail.unit_phase_wave ho hw, hm, phase_formula, pair_formula, one_mul, sub_neg_eq_add]
  rw [show ∀ y : ℝ, y / (‖c‖ * ‖z‖ ^ (2*k+a)) =
      2 * y / (2 * ‖c‖ * ‖z‖ ^ (2*k+a)) by
    intro y
    rw [mul_assoc (2 : ℝ) ‖c‖, mul_div_mul_left _ _ two_ne_zero]]
  rw [← add_div, div_lt_iff₀ hpos, zero_mul]

end Recurrence.Effective
