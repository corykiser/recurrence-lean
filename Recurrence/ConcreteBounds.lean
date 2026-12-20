import Recurrence.ReferenceDecision
import Recurrence.MatveevBridge
import Recurrence.FixedRankCost
import Recurrence.QuadraticReduction

/-!
# Uniform order-four bounds

All the arithmetic hypotheses of the analytic argument are discharged
here. The bit-machine reduction is unconditional. Its final composition
with a polynomial-time prefix decider is a separate implication.
-/

namespace Recurrence.Effective
open Complexity FromRecurrence Bisect

theorem numberFieldEstimate : NumberFieldEstimate := by
  intro K f nf σ u v T hu hv hnt hT hD huT hvT
  exact phaseInputs_numberField σ hu hv hnt hT hD huT hvT

theorem linearSpectra4 : LinearSpectra4 := numberFieldEstimate.linear

theorem indexBound4 : IndexBound4 indexConstant := numberFieldEstimate.index

/-- This includes nonminimal recurrences, repeated or zero roots, and
negative terms occurring before the end of the initial block. -/
theorem quadraticWitness4 (x : Input) (hd : x.E.order ≤ 4) (hn : ∃ i, x.seq i < 0) :
    ∃ i < 2^(indexConstant * (x.encode.length + 1)^2), x.seq i < 0 :=
  indexBound4 x hd hn

theorem firstNegativeQuery4 (x : Input) (hd : x.E.order ≤ 4) (hn : ¬ Positive4 x.encode) :
    ∃ i, FirstSpec x (some i) ∧ i.bits.length ≤ indexConstant*(x.encode.length+1)^2 ∧
      posOracle (TermCircuit.query x i) ∧
      (TermCircuit.query x i).length ≤
        slpBits (160*x.encode.length + 1152*(indexConstant*(x.encode.length+1)^2) + 167) :=
  indexBound4.first_query x hd hn

theorem violationBound4 : ViolationBound4 := linearSpectra4.small.violationBound

/-- The cost counts comparisons after model selection. A rejected input
has a negative term by exceptional_witness. -/
theorem search_degree_ten :
    ∃ A : ℕ, ∀ x : Input, x.E.order ≤ 4 →
      (¬ Admissible x ∧ ¬ Positive4 x.encode) ∨
      ∃ e o : Model, Admissible x ∧ Represents x.seq x.E.order e o ∧
        let t := A*(x.encode.length+1)^2
        let r := withCovers x e o (2^t)
        FirstSpec x r.1 ∧ (∀ i, r.1 = some i → bits i ≤ t) ∧
          r.2 ≤ 275652882*(A+2)^5*(x.encode.length+1)^10 :=
  linearSpectra4.search_degree_ten

end Recurrence.Effective

namespace Recurrence.Complexity
open Effective

/-- Executable correctness. The scan may be infeasibly long. -/
def firstNegative4 (x : Input) : Option ℕ := Reference.first indexConstant x

theorem firstNegative4_spec (x : Input) (hd : x.E.order ≤ 4) :
    FirstSpec x (firstNegative4 x) :=
  Reference.first_spec indexBound4 x hd

def decidePositive4 (w : Word) : Bool := Reference.decide4 indexConstant w

theorem decidePositive4_spec (w : Word) : decidePositive4 w = true ↔ Positive4 w :=
  Reference.decide4_spec indexBound4 w

theorem quadraticReduction4 : QuadraticReduction4 indexConstant :=
  quadratic_reduction_of_bound indexBound4

theorem positive4_iff_bounded (w : Word) :
    (Positive4 w ↔ OrdinaryPrefix4 (boundedWord indexConstant w)) ∧
    (Positive4 w ↔ Prefix4 (boundedWord indexConstant w)) :=
  bounded_correct indexBound4 w

/-- Either finite machine would suffice. The implementation hypothesis
is visible in each theorem type. -/
theorem orderFour_of_ordinary_prefix (hp : InPPosSLP OrdinaryPrefix4) :
    OrderFourPositivityInPPosSLP :=
  of_bounded_solver indexConstant (fun w => (positive4_iff_bounded w).1) hp

theorem orderFour_of_finite_prefix (hp : InPPosSLP Prefix4) :
    OrderFourPositivityInPPosSLP :=
  of_bounded_solver indexConstant (fun w => (positive4_iff_bounded w).2) hp

end Recurrence.Complexity
