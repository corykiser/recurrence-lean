import Recurrence.RotationBarrierSample

/-!
# An order-three test for all rotations with rational real part

The imaginary coordinate need not be rational. Its square d is rational
and the phase was chosen so that only this square enters the input.
-/

namespace Recurrence.CosineBarrier
open Complexity

def d (a : ℚ) : ℚ := 1 - a^2
def phaseRe (a : ℚ) (q : ℕ) : ℚ := ((4*(q:ℚ))^2 - d a) / ((4*(q:ℚ))^2 + d a)
def factor (a : ℚ) (q : ℕ) : ℚ := 8*(q:ℚ) / ((4*(q:ℚ))^2 + d a)
noncomputable def phase (z : ℂ) (a : ℚ) (q : ℕ) : ℂ :=
  ⟨(phaseRe a q : ℝ), (factor a q : ℝ) * z.im⟩

def threshold (a : ℚ) (q : ℕ) : ℚ := 1 - d a / (128*(q:ℚ)^2)

def start (a : ℚ) (q : ℕ) (i : Fin 3) : ℚ :=
  threshold a q - (if i.val = 0 then phaseRe a q else
    if i.val = 1 then phaseRe a q * a - factor a q * d a else
      phaseRe a q * (a*a-d a) - factor a q * (2*a*d a))

def sample (a : ℚ) (q : ℕ) : Input := ⟨RotationBarrier.rule a, start a q⟩

end Recurrence.CosineBarrier
