import Recurrence.ArithmeticModels
import Recurrence.ArithmeticSpectra
import Recurrence.RootGap
import Recurrence.Plateau

/-!
# From the field estimate to a bound on the actual input language

The constants are explicit and deliberately loose. The witness argument
covers every order at most four, with no simplicity or minimality condition.
-/
namespace Recurrence.Effective
open Complexity FromRecurrence

def spectralConstant : ℕ :=
  let d := residueDepth 600
  (2 + exponent 96 1) * (d + 18432 + exprHeightCoeff (d+2))

def indexConstant : ℕ := 2 * (spectralConstant+10)^2 + 4 + 260

def IndexBound4 (C : ℕ) : Prop :=
  ∀ x : Input, x.E.order ≤ 4 → (∃ i, x.seq i < 0) →
    ∃ i < 2^(C*(x.encode.length+1)^2), x.seq i < 0

theorem NumberFieldEstimate.models (nf : NumberFieldEstimate)
    (x : Input) (hd : x.E.order ≤ 4) (ha : Admissible x) (hx : x.seq ≠ 0) :
    ∃ e o : Model, Represents x.seq x.E.order e o ∧
      SpectralData e (spectralConstant * (x.encode.length+1)) ∧
      SpectralData o (spectralConstant * (x.encode.length+1)) := by
  obtain ⟨e,o,hr,he,ho⟩ := arithmetic_models x hd ha hx
  have heq : spectralConstant * (x.encode.length+1) = sizeBudget (residueDepth 600) x := by
    unfold sizeBudget heightBudget spectralConstant
    exact Nat.mul_assoc _ _ _
  rw [heq]
  exact ⟨e,o,hr,he.spectral nf hd,ho.spectral nf hd⟩

theorem NumberFieldEstimate.linear (nf : NumberFieldEstimate) : LinearSpectra4 := by
  refine ⟨spectralConstant, fun x hd ha hx => ?_⟩
  obtain ⟨e,o,hr,he,ho⟩ := nf.models x hd ha hx
  exact ⟨_,e,o,le_rfl,hr,he,ho⟩

private theorem grow_index_bound {A C L i : ℕ} (h : A ≤ C)
    (hi : i < 2^(A*(L+1)^2)) : i < 2^(C*(L+1)^2) :=
  hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h))

private theorem index_of_models {A : ℕ}
    (hs : ∀ (x : Input), x.E.order ≤ 4 → Admissible x → x.seq ≠ 0 →
      ∃ e o : Model, Represents x.seq x.E.order e o ∧
        SpectralData e (A * (x.encode.length+1)) ∧
        SpectralData o (A * (x.encode.length+1))) :
    IndexBound4 (2 * (A+10)^2 + 4 + 260) := by
  intro x hd hn
  by_cases ha : Admissible x
  · have hx : x.seq ≠ 0 := by
      intro h
      obtain ⟨i,hi⟩ := hn
      simp [h] at hi
    obtain ⟨e,o,hr,he,ho⟩ := hs x hd ha hx
    obtain ⟨i,hi,hneg⟩ := witness_from_spectra (C := A) hd le_rfl hr he ho hn
    exact ⟨i,grow_index_bound (Nat.le_add_right _ 260) hi,hneg⟩
  · obtain ⟨i,hi,hneg⟩ := exceptional_witness x hd ha
    have hi' := hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 260
      (Nat.le_self_pow (by decide : 2 ≠ 0) (x.encode.length+1))))
    exact ⟨i,grow_index_bound (Nat.le_add_left 260 (2 * (A+10)^2 + 4)) hi',hneg⟩

theorem NumberFieldEstimate.index (nf : NumberFieldEstimate) : IndexBound4 indexConstant :=
  index_of_models (A := spectralConstant) nf.models

/-- The least negative term itself can be checked by a short integer
circuit query. Minimality is a property of the selected witness. -/
theorem IndexBound4.first_query {C : ℕ} (h : IndexBound4 C)
    (x : Input) (hd : x.E.order ≤ 4) (hn : ¬ Positive4 x.encode) :
    ∃ i, FirstSpec x (some i) ∧ i.bits.length ≤ C*(x.encode.length+1)^2 ∧
      posOracle (TermCircuit.query x i) ∧
      (TermCircuit.query x i).length ≤
        slpBits (160*x.encode.length + 1152*(C*(x.encode.length+1)^2) + 167) := by
  classical
  have hn' : ∃ i, x.seq i < 0 := by
    by_contra! hp
    exact hn ((positive4_encode x).mpr ⟨hd,hp⟩)
  obtain ⟨i,hi,hneg⟩ := h x hd hn'
  have hlen := Plateau.digit_bound ((Nat.find_min' hn' hneg).trans_lt hi)
  refine ⟨Nat.find hn', ⟨Nat.find_spec hn', fun j hj => not_lt.mp (Nat.find_min hn' hj)⟩,
    hlen, (TermCircuit.query_spec _ _).mpr (Nat.find_spec hn'), ?_⟩
  exact (TermCircuit.query_length_four x hd _).trans (slpBits_mono (by omega))

end Recurrence.Effective
