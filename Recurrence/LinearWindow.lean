import Recurrence.ConcreteBounds
import Recurrence.EffectiveUltimate

/-!
# Linear bit bound for stabilization in order four

If the sequence is ultimately nonnegative, every negative term lies
before a uniform cutoff whose bit length is linear in the input length.
A rotating tail strictly below the critical value fails arbitrarily late,
so stabilization requires no quantitative return time in that branch.
-/

namespace Recurrence.Effective
open Complexity FromRecurrence

/-- A single bit budget works for analytic and periodic certificates. -/
theorem SpectralData.stable_linear {m : Model} {M : ℕ} (h : SpectralData m M) (N : ℕ)
    (hN : ∀ i ≥ N, ¬m.eval i < 0) : ∀ i ≥ 2^(9*M+17), ¬m.eval i < 0 := by
  intro i hi
  have ht : Tail.transient M ≤ i := (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show 16+8*M ≤ 9*M+17 by omega)).trans hi
  cases h with
  | real hb he =>
    have hk : Tail.transient M + 1 ≤ 2^(9*M+17) := by
      simpa using periodic_linear_bound (M := M) (p := 1) (one_le_pow₀ (by decide))
    exact stable_of_certified (real_certified hb he) N hN i (hk.trans hi)
  | residues p hp hp' he =>
    exact stable_of_certified (residues_certified hp he) N hN i
      ((periodic_linear_bound hp').trans hi)
  | divergent hb p hg => exact stable_of_analytic hb (p.tailData hg _ _) N hN i ht
  | high hb ℓ p hℓ => exact stable_of_analytic hb (p.high hℓ _ _) N hN i ht
  | nonnegative hb ℓ p hℓ hc =>
    exact stable_of_analytic hb (p.nonnegative hℓ hc _ _) N hN i ht
  | rotating hb ℓ p ph hM hT hℓ hα hβ =>
    refine stable_of_analytic hb ?_ N hN i ht
    rw [hα, hβ]
    exact p.rotating ph hM hT hℓ

/-- The common threshold allows the discarded prefix and both parities. -/
private theorem parity_threshold {A L d : ℕ} (hd : d ≤ 4) :
    d + 2 * 2^(9*(A*(L+1))+17) ≤ 2^((9*A+20)*(L+1)) := by
  have he : 9*(A*(L+1))+17+3 ≤ (9*A+20)*(L+1) := by ring_nf; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) he)
  conv_rhs => rw [pow_add _ _ 3, show (2:ℕ)^3 = 8 by decide]
  have : 0 < 2^(9*(A*(L+1))+17) := by positivity
  omega

private theorem stable_pair {x : Input} {A : ℕ} {e o : Model}
    (hd : x.E.order ≤ 4) (hr : Represents x.seq x.E.order e o)
    (he : SpectralData e (A*(x.encode.length+1))) (ho : SpectralData o (A*(x.encode.length+1)))
    (N : ℕ) (hN : ∀ i ≥ N, 0 ≤ x.seq i) :
    ∀ i ≥ 2^((9*A+20)*(x.encode.length+1)), 0 ≤ x.seq i := by
  have h₀ := he.stable_linear N (fun j hj hneg =>
    (hN (2*j+x.E.order) (by omega)).not_gt ((hr.even_sign j).mpr hneg))
  have h₁ := ho.stable_linear N (fun j hj hneg =>
    (hN (2*j+1+x.E.order) (by omega)).not_gt ((hr.odd_sign j).mpr hneg))
  intro i hi
  have ht := (parity_threshold (A := A) (L := x.encode.length) hd).trans hi
  let j := (i-x.E.order)/2
  have hj : 2^(9*(A*(x.encode.length+1))+17) ≤ j := by unfold j; omega
  have hij : i = 2*j+x.E.order ∨ i = 2*j+1+x.E.order := by unfold j; omega
  apply le_of_not_gt
  intro hneg
  rcases hij with hij | hij
  · exact h₀ j hj ((hr.even_sign j).mp (hij ▸ hneg))
  · exact h₁ j hj ((hr.odd_sign j).mp (hij ▸ hneg))

def linearWindowConstant : ℕ := 9*spectralConstant + 20

/-- Once eventual nonnegativity holds, it already holds at every index
starting at the explicit linear-bit threshold. -/
theorem linearStabilization4 (x : Input) (hd : x.E.order ≤ 4)
    (hu : ∃ N, ∀ i ≥ N, 0 ≤ x.seq i) :
    ∀ i ≥ 2^(linearWindowConstant*(x.encode.length+1)), 0 ≤ x.seq i := by
  obtain ⟨N,hN⟩ := hu
  by_cases hz : x.seq = 0
  · simp [hz]
  obtain ⟨e,o,hr,he,ho⟩ := numberFieldEstimate.models x hd
    (admissible_of_ultimate hd N hN) hz
  exact stable_pair hd hr he ho N hN

theorem ultimate4_iff_linear_suffix (x : Input) :
    Ultimate4 x.encode ↔ x.E.order ≤ 4 ∧
      ∀ i ≥ 2^(linearWindowConstant*(x.encode.length+1)), 0 ≤ x.seq i := by
  constructor
  · rintro ⟨y,hy,hd,hu⟩
    have he := Input.encode_injective hy
    subst y
    exact ⟨hd, linearStabilization4 x hd hu⟩
  · rintro ⟨hd,hs⟩
    exact ⟨x,rfl,hd,_,hs⟩

/-- The bound applies to every violation, including the last one. -/
theorem linearViolation4 (x : Input) (hd : x.E.order ≤ 4)
    (hu : ∃ N, ∀ i ≥ N, 0 ≤ x.seq i) (i : ℕ) (hi : x.seq i < 0) :
    i < 2^(linearWindowConstant*(x.encode.length+1)) :=
  lt_of_not_ge fun h => (linearStabilization4 x hd hu i h).not_gt hi

theorem linearWitness4_of_ultimate (x : Input) (hd : x.E.order ≤ 4)
    (hu : ∃ N, ∀ i ≥ N, 0 ≤ x.seq i) (hn : ∃ i, x.seq i < 0) :
    ∃ i < 2^(linearWindowConstant*(x.encode.length+1)), x.seq i < 0 := by
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,linearViolation4 x hd hu i hi,hi⟩

end Recurrence.Effective
