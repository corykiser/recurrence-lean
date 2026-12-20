import Recurrence.Input
import Mathlib.Analysis.Complex.Basic

/-!
# Rational inputs testing the spacing of rotation powers

The oscillatory part is Re(η zⁿ), where z has rational coordinates a, b.
The rational phase η is a point of the unit circle obtained by stereographic
projection with parameter 1/(4q). The threshold is just below one.
-/

namespace Recurrence.RotationBarrier
open Complexity

noncomputable def rotation (a b : ℚ) : ℂ := ⟨(a : ℝ), (b : ℝ)⟩

def phaseRe (q : ℕ) : ℚ := ((4*(q:ℚ))^2 - 1) / ((4*(q:ℚ))^2 + 1)
def phaseIm (q : ℕ) : ℚ := 8*(q:ℚ) / ((4*(q:ℚ))^2 + 1)
noncomputable def phase (q : ℕ) : ℂ := rotation (phaseRe q) (phaseIm q)

def threshold (q : ℕ) : ℚ := 1 - 1 / (128*(q:ℚ)^2)

def rule (a : ℚ) : LinearRecurrence ℚ where
  order := 3
  coeffs i := if i.val = 0 then 1 else if i.val = 1 then -(2*a+1) else 2*a+1

def start (a b : ℚ) (q : ℕ) (i : Fin 3) : ℚ :=
  threshold q - (if i.val = 0 then phaseRe q else
    if i.val = 1 then phaseRe q * a - phaseIm q * b else
      phaseRe q * (a*a-b*b) - phaseIm q * (a*b+b*a))

def sample (a b : ℚ) (q : ℕ) : Input := ⟨rule a, start a b q⟩

end Recurrence.RotationBarrier
