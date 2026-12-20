import Recurrence.ReducedClock
import Recurrence.ReducedBitsCorrect

/-!
# Restoring validation of reduced rational fields

All transitions use only the finite control and the top stack symbols.
The same validator works for every oracle. On valid words it restores
the input and clears the work and query stacks.
-/

namespace Recurrence.Complexity.Reduced
open ParserMachine

variable (O : Word → Prop)

/-- A pair of total digit length N costs at most 16 (N+1)² transitions,
including the final halt. Both stacks retain the words below the pair. -/
theorem checksPair : ChecksPair O machine 4 :=
  checksPair_of_rounds O ReducedBits.correct

/-- Check all numerator-denominator pairs on a syntactically framed word. -/
theorem checksReduced : ChecksReduced O (ReducedWrapper.machine machine) 10 :=
  (checksPair O).reduced

/-- Decide canonical syntax and reducedness together on arbitrary words. -/
theorem valid_filter : FiltersInOracleP O Valid := (checksPair O).valid_filter

/-- The bounded solver may be specified just on canonical encodings. -/
theorem prefix4_of_solver {R : Type} [Fintype R] {B : Machine R} {j : ℕ}
    (hs : SearchesValid B j) : InPPosSLP Prefix4 :=
  prefix4_of_valid (checksReduced posOracle) hs

end Recurrence.Complexity.Reduced
