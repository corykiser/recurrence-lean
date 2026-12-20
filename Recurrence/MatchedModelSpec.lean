import Recurrence.IndexBound

/-!
# Matching a positive subcritical limit to a real characteristic root

The condition concerns only the two parity models representing the input
after the fixed shift. A nonzero co-dominant real root supplies the modulus
of the oscillatory characteristic root.
-/

namespace Recurrence.Effective
open Complexity FromRecurrence OrderFour RealModes

def Matches (x : Input) (m : Model) : Prop :=
  m.b = 1 → ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 →
    Tail.FiniteLimit (evaluate m.a) m.α m.β ℓ (spectralConstant*(x.encode.length+1)) →
    ∃ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z.im ≠ 0 ∧
      m.α = -Tail.turns (step z) ∧
      ∃ r : ℝ, (r : ℂ) ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots ∧ ‖z‖ = |r|

def HasMatchedModels4 : Prop :=
  ∀ x : Input, x.E.order ≤ 4 → Admissible x → x.seq ≠ 0 →
    ∃ e o : Model, Represents x.seq x.E.order e o ∧
      ModelData x 600 e ∧ ModelData x 600 o ∧ Matches x e ∧ Matches x o

/-- An additive height and power-length estimate for nonperiodic root
directions whose modulus is also attained by a real root. -/
def MatchedRootSeparation4 (C : ℕ) : Prop :=
  ∀ x : Input, x.E.order ≤ 4 → Admissible x →
    ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z.im ≠ 0 →
      (∀ p : ℕ, 0 < p → step z ^ p ≠ 1) →
      ∀ r : ℝ, (r : ℂ) ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots → ‖z‖ = |r| →
        ∀ p : ℕ, 0 < p →
          1 ≤ (2:ℝ)^(C*(x.encode.length+1+p.bits.length))*‖step z ^ p - 1‖

end Recurrence.Effective
