import Recurrence.OrderFourCost
import Recurrence.Quadratic

/-!
# Quintic comparison budget for fixed order

Keep the model ranks independent of the horizon throughout the cover
construction. A progression has numerator rank at most 126. Each ratio
comparison has rank at most 84. Only the cost of constructing records
contributes degree four to a single prefix test. The adaptive search adds
one further factor of the binary length.

All costs refer to the same comparison trace as `withCovers`. Generating
the models and implementing comparisons in bit operations remain separate.
-/
noncomputable section
namespace Recurrence.ConstructionCost

open RealModes Compression Records Search ArcCover Pieces Bisect
open SearchCost (bits_le)

private theorem progression_fixed (a d : List Mode) (α : ℝ) (r : Run) {X : ℕ}
    (ha : rank a ≤ 42) (hd : rank d ≤ 1) (ht : bits (r.count+1) + 1 ≤ X) :
    progression a d α r ≤ 111132*X := by
  have h₁ := (sample_rank r.base r.step a).trans ha
  have h₂ := (sample_rank r.base r.step d).trans hd
  have hr : rank (numeratorModes (sample r.base r.step a) (sample r.base r.step d)
      (delta α r)) ≤ 126 :=
    (numerator_rank _ _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h₁)
      (Nat.pow_le_pow_left h₂ 2))
  unfold progression
  exact (SignCover.blockTrace_length _ _).trans
    ((Nat.mul_le_mul (Nat.pow_le_pow_left hr 2)
      (show 7 + 2 * bits (r.count+1) ≤ 7*X by omega)).trans_eq (by ring))

private def sideBound (X : ℕ) := 12*X^4 + 111132*X^2

private theorem side_fixed (a d : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a ≤ 42) (hd : rank d ≤ 1) (ht : bits H + 1 ≤ X) :
    sideCost a d α β H ≤ sideBound X := by
  have hlen : (runsFor α β H).length ≤ X := by
    unfold runsFor
    split
    · exact (ConstructRecords.runs_length _ H).trans ht
    · simp
  have h := sum_bound _ (progression a d α) X (111132*X) hlen (by
    intro r hr
    unfold runsFor at hr
    split at hr
    · rename_i hh
      have hv := (ConstructRecords.runs_spec (ConstructRecords.realCmp_spec α β) hh).2.2.1 r hr
      have h₁ := hv.2.2.2.1
      have h₂ := Nat.le_mul_of_pos_right r.count hv.1
      have h' := bits_le (by omega : r.count+1 ≤ H) (Nat.le_refl (bits H))
      exact progression_fixed a d α r ha hd (by omega)
    · simp at hr)
  exact Nat.add_le_add (record_le ht) (h.trans_eq (by ring))

private theorem both_fixed (a d : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a ≤ 42) (hd : rank d ≤ 1) (ht : bits H + 1 ≤ X) :
    both a d α β H ≤ 2*sideBound X := by
  unfold both
  split
  · exact Nat.zero_le _
  · rw [two_mul]
    exact Nat.add_le_add (side_fixed _ _ _ _ _ ha hd ht) (side_fixed _ _ _ _ _ ha hd ht)

private def ratioBound (X : ℕ) := 84^2*(7*X) + 169*(2*sideBound X)

private theorem ratio_fixed (a d : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a ≤ 42) (hd : rank d ≤ 1) (ht : bits H + 1 ≤ X) :
    ratio a d α β H ≤ ratioBound X := by
  have hr : rank (comparisonModes a d) ≤ 84 :=
    (comparison_rank _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hd)
  apply partition_le _ _ _ hr ht (by omega : 2 * rank (comparisonModes a d) + 1 ≤ 169)
  intro p hp
  have h₁ := (sample_rank p.start 1 a).trans ha
  have h₂ := (sample_rank p.start 1 d).trans hd
  have hh := (Nat.succ_le_succ (bits_le hp (Nat.le_refl (bits H)))).trans ht
  simp only [directed]
  split
  · exact both_fixed _ _ _ _ _ h₁ h₂ hh
  · exact both_fixed _ _ _ _ _ ((sample_rank _ _ _).trans h₁)
      ((sample_rank _ _ _).trans h₂) hh

private theorem signed_fixed (a b : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a ≤ 41) (hb : rank b ≤ 1) (ht : bits H + 1 ≤ X) :
    signed a b α β H ≤ ratioBound X := by
  unfold signed
  split
  · exact ratio_fixed _ _ _ _ _ (by omega) hb ht
  split
  · have h := product_rank (constant (-1)) b
    rw [constant_rank, one_mul] at h
    exact ratio_fixed _ _ _ _ _ (by omega) (h.trans hb) ht
  · exact ratio_fixed _ _ _ _ _ (by rw [rank_append, constant_rank]; omega)
      (constant_rank _).le ht

private def prefixBoundFixed (X : ℕ) := 7*X + 3*ratioBound X

private theorem prefix_fixed (a b : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a ≤ 41) (hb : rank b ≤ 1) (ht : bits H + 1 ≤ X) :
    prefixCost a b α β H ≤ prefixBoundFixed X := by
  refine le_trans (b := 1^2*(7*X) + 3*ratioBound X) ?_ (le_of_eq (by
    simp only [prefixBoundFixed,one_pow,one_mul]))
  apply partition_le _ _ _ hb ht (by omega)
  intro p hp
  exact signed_fixed _ _ _ _ _ ((sample_rank _ _ _).trans ha)
    ((sample_rank _ _ _).trans hb)
    ((Nat.succ_le_succ (bits_le hp (le_refl (bits H)))).trans ht)

end Recurrence.ConstructionCost

namespace Recurrence.Complexity
open FromRecurrence Bisect RealModes ConstructionCost

private theorem buildParity_quintic (x : Input) (e o m : Model) (d H : ℕ)
    (hr : rank m.a ≤ 41) :
    buildParity x e o m d H ≤ (bits H + 1)*prefixBoundFixed (bits H + 1) := by
  let s := queries (prefixTest x.seq x.E.order e o) H
  have hl : s.length ≤ bits H + 1 := (queries_length_le _ _).trans (by omega)
  unfold buildParity
  apply ConstructionCost.sum_bound _ _ _ _ hl
  intro n hn
  have hn' := (query_in_range hn).2
  have hle : parityLength d n ≤ H := by unfold parityLength; omega
  exact prefix_fixed _ _ _ _ _ hr (constant_rank _).le
    (Nat.succ_le_succ (SearchCost.bits_le hle (Nat.le_refl _)))

private theorem parity_cubic (d A B t : ℕ) (hd : d ≤ 4) (ha : A ≤ 41) (hb : B ≤ 41) :
    parityBudget d A B t ≤ 49956484*(t+1)^3 := by
  have h (r : ℕ) (hr : r ≤ 41) :
      885*(r+1)^2*2^4*(t+1)^3 ≤ 24978240*(t+1)^3 := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : r+1 ≤ 42) 2)))
  have ht : t*d ≤ 4*(t+1)^3 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul hd ((Nat.le_succ t).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  have h₁ := h A ha
  have h₂ := h B hb
  unfold parityBudget
  omega

/-- The charged comparison count as a polynomial of the binary length plus one. -/
def quinticBudget (X : ℕ) := 24336*X^5 + 275332180*X^3 + 296366*X^2

theorem withCovers_quintic (x : Input) (e o : Model) (H : ℕ)
    (hd : x.E.order ≤ 4) (he : rank e.a ≤ 41) (ho : rank o.a ≤ 41) :
    (withCovers x e o H).2 ≤ quinticBudget (bits H + 1) := by
  have h := (measuredSearch_le x x.E.order e o H).trans (parity_cubic _ _ _ _ hd he ho)
  have h₁ := buildParity_quintic x e o e x.E.order H he
  have h₂ := buildParity_quintic x e o o (x.E.order+1) H ho
  refine (Nat.add_le_add (Nat.add_le_add h h₁) h₂).trans_eq ?_
  unfold quinticBudget prefixBoundFixed ratioBound sideBound
  ring

/-- For every admissible input a single pair of models works at every
horizon. The budget includes generating covers for both parity models. -/
theorem orderFour_comparison_quintic (x : Input) (hd : x.E.order ≤ 4) :
    (¬ Admissible x ∧ ¬ Positive4 x.encode) ∨
    ∃ e o : Model, Admissible x ∧ Represents x.seq x.E.order e o ∧ ∀ H : ℕ,
      let r := withCovers x e o H
      (match r.1 with
        | none => ∀ i < H, 0 ≤ x.seq i
        | some i => i < H ∧ x.seq i < 0 ∧ ∀ j < i, 0 ≤ x.seq j) ∧
      r.2 ≤ quinticBudget (bits H + 1) := by
  by_cases ha : Admissible x
  · obtain ⟨e,o,he,ho,hr⟩ := bounded_models x hd ha
    exact .inr ⟨e,o,ha,hr,fun H => ⟨(measuredSearch_spec hr H).1,
      withCovers_quintic x e o H hd he ho⟩⟩
  · exact .inl ⟨ha, RejectReason.sound (.inr ⟨x,rfl,hd,ha⟩)⟩

end Recurrence.Complexity

namespace Recurrence.Effective
open FromRecurrence Complexity Bisect

private theorem budget_tenth (A L : ℕ) :
    quinticBudget (bits (2^(A*(L+1)^2)) + 1) ≤ 275652882*(A+2)^5*(L+1)^10 := by
  let t := A*(L+1)^2
  let X := bits (2^t) + 1
  have hb : bits (2^t) ≤ t+1 :=
    bits_le_of_lt_two_pow (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))
  have h : X ≤ (A+2)*(L+1)^2 := by
    have hL : 1 ≤ (L+1)^2 := one_le_pow₀ (by omega)
    rw [Nat.add_mul]
    dsimp only [X, t] at *
    omega
  have h₃ : X^3 ≤ X^5 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have h₂ : X^2 ≤ X^5 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  change quinticBudget X ≤ _
  calc
    _ ≤ 275652882*X^5 := by unfold quinticBudget; omega
    _ ≤ 275652882*((A+2)*(L+1)^2)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc]

/-- Under the linear spectral certificate hypothesis, the selected
models give a first-index answer with a degree-ten comparison bound
in the encoded input length. No cost for model synthesis is included. -/
theorem LinearSpectra4.search_degree_ten (hs : LinearSpectra4) :
    ∃ A : ℕ, ∀ x : Input, x.E.order ≤ 4 →
      (¬ Admissible x ∧ ¬ Positive4 x.encode) ∨
      ∃ e o : Model, Admissible x ∧ Represents x.seq x.E.order e o ∧
        let t := A*(x.encode.length+1)^2
        let r := withCovers x e o (2^t)
        FirstSpec x r.1 ∧ (∀ i, r.1 = some i → bits i ≤ t) ∧
          r.2 ≤ 275652882*(A+2)^5*(x.encode.length+1)^10 := by
  obtain ⟨A, hw⟩ := hs.quadratic
  refine ⟨A, fun x hd => ?_⟩
  rcases orderFour_comparison_quintic x hd with hn | ⟨e,o,ha,hr,h⟩
  · exact .inl hn
  refine .inr ⟨e,o,ha,hr,?_⟩
  let t := A*(x.encode.length+1)^2
  obtain ⟨hspec, hcost⟩ := h (2^t)
  refine ⟨?_, ?_, hcost.trans (budget_tenth _ _)⟩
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

end Recurrence.Effective
