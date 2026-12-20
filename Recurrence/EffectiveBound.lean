import Recurrence.EffectiveCertificate
import Recurrence.HorizonReduction

/-!
# Applying the spectral estimates to the uniform machine reduction

The hypotheses on spectral size and the machine for the finite prefix remain
explicit. No spectral data at all are required for an identically zero input.
-/

namespace Recurrence.Effective
open FromRecurrence Complexity

/-- Polynomial-size parity expansions for nonzero admitted order-four inputs.
This is a mathematical size obligation, independent of machine encodings
of the intermediate real numbers. -/
def SmallSpectra4 : Prop :=
  ∃ k : ℕ, ∀ x : Input, x.E.order ≤ 4 → Admissible x → x.seq ≠ 0 →
    ∃ (M : ℕ) (e o : Model), M ≤ (x.encode.length+2)^k ∧
      Represents x.seq x.E.order e o ∧ SpectralData e M ∧ SpectralData o M

theorem SmallSpectra4.violationBound (h : SmallSpectra4) : ViolationBound4 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨degree k, fun x hd ha hn => ?_⟩
  have hz : x.seq ≠ 0 := by
    intro he
    obtain ⟨i, hi⟩ := hn
    simp [he] at hi
  obtain ⟨M,e,o,hm,hr,he,ho⟩ := hk x hd ha hz
  obtain ⟨K₀,K₁,hc0,hc1,hb⟩ := certificates hd he ho
  obtain ⟨i,hi,hneg⟩ := (combine_cutoffs hr hc0 hc1).mp hn
  exact ⟨i, hi.trans_le (hb.trans (Nat.pow_le_pow_right (by decide) (budget_le hm))), hneg⟩

/-- Conditional reduction for the original binary language, including the
actual horizon-writing machine and the cost of its output. -/
theorem orderFour_of_spectralData (hs : SmallSpectra4) (hp : InPPosSLP Prefix4) :
    OrderFourPositivityInPPosSLP :=
  orderFour_of_prefix hs.violationBound hp

end Recurrence.Effective
