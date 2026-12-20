import Recurrence.OrderFourCost
import Recurrence.EffectiveBound
import Recurrence.FirstIndex

/-!
# A quadratic number of index bits from linear spectral size

This file separates two issues. A certificate pair of size M forces a cutoff
with O(M²) bits. A separate hypothesis, LinearSpectra4, relates M to the
original binary input length. The models used by the comparison algorithm
need not be the ones appearing in the size argument.
-/

namespace Recurrence.Effective
open FromRecurrence Complexity Bisect

def LinearSpectra4 : Prop :=
  ∃ C : ℕ, ∀ x : Input, x.E.order ≤ 4 → Admissible x → x.seq ≠ 0 →
    ∃ (M : ℕ) (e o : Model), M ≤ C*(x.encode.length+1) ∧
      Represents x.seq x.E.order e o ∧ SpectralData e M ∧ SpectralData o M

theorem budget_linear {M L C : ℕ} (h : M ≤ C*(L+1)) :
    budget M ≤ (2*(C+10)^2+4)*(L+1)^2 := by
  have h₁ : M + 10 ≤ (C+10)*(L+1) := by rw [Nat.add_mul]; omega
  have h₂ := Nat.pow_le_pow_left h₁ 2
  rw [mul_pow] at h₂
  have h₃ : 1 ≤ (L+1)^2 := one_le_pow₀ (by omega)
  unfold budget
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Works for any supplied pair of parity certificates. -/
theorem witness_from_spectra {x : Input} {M C : ℕ} {e o : Model}
    (hd : x.E.order ≤ 4) (hm : M ≤ C*(x.encode.length+1))
    (hr : Represents x.seq x.E.order e o) (he : SpectralData e M) (ho : SpectralData o M)
    (hn : ∃ i, x.seq i < 0) :
    ∃ i < 2^((2*(C+10)^2+4)*(x.encode.length+1)^2), x.seq i < 0 := by
  obtain ⟨K₀, K₁, hc0, hc1, hb⟩ := certificates hd he ho
  obtain ⟨i, hi, hneg⟩ := (combine_cutoffs hr hc0 hc1).mp hn
  exact ⟨i, hi.trans_le (hb.trans (Nat.pow_le_pow_right (by decide) (budget_linear hm))), hneg⟩

theorem LinearSpectra4.quadratic (hs : LinearSpectra4) :
    ∃ A : ℕ, ∀ x : Input, x.E.order ≤ 4 → Admissible x → (∃ i, x.seq i < 0) →
      ∃ i < 2^(A*(x.encode.length+1)^2), x.seq i < 0 := by
  obtain ⟨C, hc⟩ := hs
  refine ⟨2*(C+10)^2+4, fun x hd ha hn => ?_⟩
  have hz : x.seq ≠ 0 := by
    intro he
    obtain ⟨i, hi⟩ := hn
    simp [he] at hi
  obtain ⟨M,e,o,hm,hr,he,ho⟩ := hc x hd ha hz
  exact witness_from_spectra hd hm hr he ho hn

/-- The least hit, or a global nonnegativity conclusion, with cover costs.
The cost model counts comparisons and presupposes the selected models. -/
theorem LinearSpectra4.search (hs : LinearSpectra4) :
    ∃ A : ℕ, ∀ x : Input, x.E.order ≤ 4 →
      (¬ Admissible x ∧ ¬ Positive4 x.encode) ∨
      ∃ e o : Model, Admissible x ∧ Represents x.seq x.E.order e o ∧
        let t := A*(x.encode.length+1)^2
        let r := withCovers x e o (2^t)
        FirstSpec x r.1 ∧ (∀ i, r.1 = some i → bits i ≤ t) ∧
          r.2 ≤ 4*(t+1) + 4896*(t+43)^12 := by
  obtain ⟨A, hw⟩ := hs.quadratic
  refine ⟨A, fun x hd => ?_⟩
  rcases orderFour_comparison_bound x hd with hn | ⟨e,o,ha,hr,h⟩
  · exact .inl hn
  refine .inr ⟨e,o,ha,hr,?_⟩
  let t := A*(x.encode.length+1)^2
  obtain ⟨hspec, hcost⟩ := h (2^t)
  refine ⟨?_, ?_, ?_⟩
  · cases hres : (withCovers x e o (2^t)).1 with
    | none =>
      rw [hres] at hspec
      intro i
      by_contra! hi
      obtain ⟨j,hj,hneg⟩ := hw x hd ha ⟨i, hi⟩
      exact (hspec j hj).not_gt hneg
    | some i =>
      rw [hres] at hspec
      exact ⟨hspec.2.1, hspec.2.2⟩
  · intro i hi
    rw [hi] at hspec
    exact bits_le_of_lt_two_pow hspec.1
  · have hb : bits (2^t) ≤ t+1 :=
      bits_le_of_lt_two_pow (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))
    exact hcost.trans (Nat.add_le_add (Nat.mul_le_mul_left 4 hb)
      (Nat.mul_le_mul_left 4896 (Nat.pow_le_pow_left (by change bits (2^t)+42 ≤ t+43; omega) _)))

end Recurrence.Effective
