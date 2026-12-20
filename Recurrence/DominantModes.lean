import Recurrence.GroupedModes
import Recurrence.ModeBounds
import Recurrence.EffectiveCertificate

/-!
# Extracting a dominant mode with quantitative separation

After grouping equal bases, choose the greatest remaining base and the
highest nonzero coefficient on that row. Bounds for arithmetic expressions
supply both separation of the divided bases from one and the lower bound
for the leading coefficient. A second classification distinguishes growing
signals from a constant plus decaying terms.
-/

noncomputable section
namespace Recurrence.Effective.RawModes
open Complexity Finset

variable {x : Input} {S : Set ℂ} {d M : ℕ} {A : ℕ → ℝ} (r : RawModes x S d A)

private def padded (i j : ℕ) := if j ≤ d then r.coeff i j else 0

private def row (i n : ℕ) := ∑ j ∈ range (d+1), r.coeff i j * (n:ℝ)^j

private theorem pad_size (h : ModeBounds x S d M) (i : ℕ) (hi : i ∈ r.terms) (j : ℕ) :
    |r.padded i j| ≤ 2^M := by
  unfold padded
  split
  · exact h.small (r.coeffs i hi j (by assumption))
  · rw [abs_zero]; positivity

private theorem pad_sum (hd : d ≤ M) (i n : ℕ) :
    (∑ j ∈ range (M+1), r.padded i j * (n:ℝ)^j) = r.row i n := by
  unfold row
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (show d+1 ≤ M+1 by omega)) ?_)
  · refine sum_congr rfl fun j hj => ?_
    rw [padded, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
  · intro j _ hj
    have h : ¬ j ≤ d := fun h => hj (mem_range.mpr (Nat.lt_succ_of_le h))
    rw [padded, ite_eq_right h, zero_mul]

private theorem top_degree {i : ℕ} (hn : ∃ j ≤ d, r.coeff i j ≠ 0) :
    ∃ k ≤ d, r.coeff i k ≠ 0 ∧ ∀ n,
      r.row i n = r.coeff i k * (n:ℝ)^k +
        ∑ j ∈ range k, r.coeff i j * (n:ℝ)^j := by
  let s := (range (d+1)).filter fun j => r.coeff i j ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨j, hj, hn⟩ := hn
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image s id hs
  obtain ⟨hk, hn⟩ := mem_filter.mp hk
  have hkd : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
  refine ⟨k, hkd, hn, fun n => ?_⟩
  rw [add_comm, ← sum_range_succ]
  symm
  refine sum_subset (range_mono (show k+1 ≤ d+1 by omega)) fun j hj hj' => ?_
  have hz : r.coeff i j = 0 := by
    by_contra h
    exact hj' (mem_range.mpr (Nat.lt_succ_of_le (hmax j (mem_filter.mpr ⟨hj, h⟩))))
  rw [hz, zero_mul]

private theorem dominant (h : ModeBounds x S d M)
    (hinj : Set.InjOn r.base r.terms)
    (hn : ∀ i ∈ r.terms, ∃ j ≤ d, r.coeff i j ≠ 0) (hne : r.terms.Nonempty) :
    ∃ p : Leading ℕ A M, ExprBound x S d (p.base : ℂ) ∧
      ExprBound x S d (p.lead : ℂ) ∧ ∀ i ∈ r.terms, r.base i ≤ p.base := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image r.terms r.base hne
  obtain ⟨k, hk, hne, he⟩ := r.top_degree (hn i hi)
  have hp := r.positive i hi
  have hbase := r.bases i hi
  have hlead := r.coeffs i hi k hk
  let t := r.terms.erase i
  have hs : t ⊆ r.terms := erase_subset _ _
  have hsep (l : ℕ) (hl : l ∈ t) :
      0 ≤ r.base l / r.base i ∧ r.base l / r.base i ≤ 1 - 1 / 2^M := by
    have hlt : r.base l < r.base i :=
      (hmax l (hs hl)).lt_of_ne fun heq => (mem_erase.mp hl).1 (hinj (hs hl) hi heq)
    refine ⟨(div_pos (r.positive l (hs hl)) hp).le, h.below ?_ ((div_lt_one hp).mpr hlt)⟩
    rw [Complex.ofReal_div]
    exact (r.bases l (hs hl)).div hbase
  refine ⟨⟨r.base i, hp, k, hk.trans h.depth, r.coeff i k, h.large hlead hne, r.coeff i,
    fun j hj => h.small (r.coeffs i hi j (by omega)), t,
    (card_le_card hs).trans (r.count.trans h.depth), r.padded,
    fun l hl j _ => r.pad_size h l (hs hl) j, fun l => r.base l / r.base i, hsep, ?_⟩,
    hbase, hlead, hmax⟩
  intro n
  rw [r.expansion]
  change (∑ l ∈ r.terms, r.row l n * r.base l ^ n) = _
  rw [← add_sum_erase _ _ hi, he, mul_add, mul_sum]
  congr 1
  · rw [mul_comm]
  · refine sum_congr rfl fun l _ => ?_
    rw [r.pad_sum h.depth, div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero n hp.ne')]

private theorem decaying (h : ModeBounds x S d M) (hlt : ∀ i ∈ r.terms, r.base i < 1) :
    Nonempty (Baseline A 0 M) := by
  refine ⟨⟨r.terms, r.count.trans h.depth, r.padded, fun i hi j _ => r.pad_size h i hi j,
    r.base, fun i hi => ⟨(r.positive i hi).le,
      h.below ((r.bases i hi).mono (Nat.le_succ d)) (hlt i hi)⟩, ?_⟩⟩
  intro n
  rw [zero_add, r.expansion]
  refine sum_congr rfl fun i _ => ?_
  rw [r.pad_sum h.depth]
  rfl

private theorem constant_lead (p : Leading ℕ A M) (hb : p.base = 1) (hd : p.d = 0) :
    Nonempty (Baseline A p.lead M) := by
  refine ⟨⟨p.terms, p.count, p.coeff, p.size, p.ratio, p.separated, ?_⟩⟩
  intro n
  rw [p.expansion, hb, hd]
  simp

/-- Every finite expansion with a uniform arithmetic bound supplies real
sign data and either a growing mode or a separated finite baseline. -/
theorem classify (r : RawModes x S d A) (h : ModeBounds x S (2*d) M) :
    RealExpansion A M ∧ ((∃ p : Leading ℕ A M, p.Growing) ∨
      ∃ ℓ, Nonempty (Baseline A ℓ M) ∧ (ℓ ≠ 1 → margin M ≤ |ℓ - 1|)) := by
  obtain ⟨s, hinj, hn⟩ := r.group
  have h0 : (0:ℝ) ≠ 1 → margin M ≤ |(0:ℝ) - 1| := by
    apply h.away
    rw [Complex.ofReal_zero]
    exact .zero
  by_cases hs : s.terms.Nonempty
  · obtain ⟨p, hb, hc, hm⟩ := s.dominant h hinj hn hs
    refine ⟨.inr ⟨p⟩, ?_⟩
    rcases lt_trichotomy p.base 1 with hlt | he | hgt
    · exact .inr ⟨0, s.decaying h (fun i hi => (hm i hi).trans_lt hlt), h0⟩
    · by_cases hd : p.d = 0
      · exact .inr ⟨p.lead, constant_lead p he hd, h.away (hc.mono (Nat.le_succ _))⟩
      exact .inl ⟨p, .inr ⟨he.ge, Nat.pos_of_ne_zero hd⟩⟩
    · have ht := h.away (hb.mono (Nat.le_succ _)) hgt.ne'
      rw [abs_of_pos (sub_pos.mpr hgt)] at ht
      exact .inl ⟨p, .inl (by linarith)⟩
  · have hz : A = 0 := by
      funext n
      rw [s.expansion, not_nonempty_iff_eq_empty.mp hs, sum_empty]
      rfl
    exact ⟨.inl hz, .inr ⟨0, s.decaying h (fun i hi => (hs ⟨i, hi⟩).elim), h0⟩⟩

end Recurrence.Effective.RawModes
