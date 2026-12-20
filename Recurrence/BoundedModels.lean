import Recurrence.BoundedForm
import Recurrence.HorizonReduction
import Recurrence.ConstructionCost

/-!
# A uniform comparison bound for rational inputs of order at most four

The parity models here carry a numerical rank bound. It is independent
of the requested horizon, the heights of the coefficients, and the choice
of one of the two residues. No algebraic root or logarithm estimates enter
this part of the proof.
-/

noncomputable section
namespace Recurrence.Decomposition
open Polynomial OrderFour RealModes
open scoped ComplexConjugate

theorem bounded_decompose (s : Multiset ℂ) (hshape : OnePair s) (hn : (0 : ℂ) ∉ s)
    (f : ℕ → ℂ) (hf : aeval forward (s.map fun z => X - C z).prod f = 0) :
    ∃ (g : ℕ → ℝ) (c z : ℂ), (∃ d ≤ s.card, BReal d g) ∧ z ≠ 0 ∧
      ∀ n : ℕ, (f n).re = g n + pair c z n := by
  rcases hshape with hr | ⟨z, hi, t, rfl, ht⟩
  · exact ⟨_, 0, 1, ⟨s.card, le_rfl, bounded_real_form s hr hn f hf⟩, one_ne_zero,
      fun n => by simp [pair]⟩
  have hz : z ≠ 0 := by rintro rfl; exact hi rfl
  have hc : (conj z).im ≠ 0 := by simpa using hi
  have h₁ : z ∉ conj z ::ₘ t := by
    intro h
    rcases Multiset.mem_cons.mp h with he | h
    · exact hi (Complex.conj_eq_iff_im.mp he.symm)
    · exact hi (ht _ h)
  have h₂ : conj z ∉ t := fun h => hc (ht _ h)
  rw [Multiset.map_cons, Multiset.prod_cons] at hf
  obtain ⟨d, v, hv, hv'⟩ := project _ z (product_eval_ne h₁) f hf
  rw [Multiset.map_cons, Multiset.prod_cons] at hv
  obtain ⟨e, w, hw, hw'⟩ := project _ (conj z) (product_eval_ne h₂) v hv
  have ht0 : (0 : ℂ) ∉ t :=
    fun h => hn (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
  refine ⟨_, (d + conj e)/2, z, ⟨t.card, by simp only [Multiset.card_cons]; omega, bounded_real_form t ht ht0 w hw⟩, hz, fun n => ?_⟩
  rw [hv', hw', Complex.add_re, Complex.add_re, combine_pair]
  ring


def LowRank (u : ℕ → ℚ) : Prop :=
  ∀ a : ℕ, ∃ (ms : List Mode) (b : ℝ) (η ω : ℂ),
    rank ms ≤ 41 ∧ (b = 0 ∨ b = 1) ∧ ‖η‖ = 1 ∧ ‖ω‖ = 1 ∧
    ∀ k : ℕ, u (2*k+a) < 0 ↔ evaluate ms k - b * (η * ω^k).re < 0

/-- Sign representation directly from a supplied factored annihilator. -/
theorem lowRank_of_annihilated (s : Multiset ℂ) (hs : s.card ≤ 4) (u : ℕ → ℚ)
    (hshape : OnePair s) (hzero : 0 ∉ s)
    (hf : aeval forward (s.map fun z => X - C z).prod (fun n => (u n : ℂ)) = 0) :
    LowRank u := by
  obtain ⟨g, c, z, ⟨d,hd,hg⟩, hz, hu'⟩ := bounded_decompose s hshape hzero (fun n => (u n : ℂ)) hf
  have eq (n : ℕ) : u n < 0 ↔ g n + pair c z n < 0 := by
    rw [← hu' n, Complex.ratCast_re]
    exact_mod_cast Iff.rfl
  have hcap : cap d ≤ 41 := (cap_mono (hd.trans hs)).trans (le_of_eq cap_four)
  intro a
  by_cases hc : c = 0
  · obtain ⟨ms, hr, hm⟩ := hg.parity a 1 1 one_ne_zero
    refine ⟨ms, 0, 1, 1, hr.trans hcap, Or.inl rfl, norm_one, norm_one, fun k => ?_⟩
    rw [eq, hm]
    simp [hc, pair]
  obtain ⟨ms, hr, hm⟩ := hg.parity a (2 * ‖c‖) ‖z‖ (norm_ne_zero_iff.mpr hz)
  obtain ⟨ho, hs⟩ := phase_units hc hz a
  refine ⟨ms, 1, offset c z a, step z, hr.trans hcap, Or.inr rfl, ho, hs, fun k => ?_⟩
  have hd : 0 < 2 * ‖c‖ * ‖z‖ ^ (2 * k + a) :=
    mul_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hc)) (pow_pos (norm_pos_iff.mpr hz) _)
  rw [eq, hm, phase_formula, pair_formula, one_mul, sub_neg_eq_add]
  rw [show ∀ x : ℝ, x / (‖c‖ * ‖z‖ ^ (2 * k + a)) =
      2 * x / (2 * ‖c‖ * ‖z‖ ^ (2 * k + a)) by
    intro x
    rw [mul_assoc (2 : ℝ) ‖c‖, mul_div_mul_left _ _ two_ne_zero]]
  rw [← add_div, div_lt_iff₀ hd, zero_mul]

theorem LowRank.shift {u : ℕ → ℚ} (h : LowRank u) (d : ℕ) :
    LowRank (fun n => u (n+d)) := by
  intro a
  simpa only [Nat.add_assoc] using h (a+d)

/-- Remove zero roots. No test of nonnegativity is needed to choose a shift. -/
theorem strip_bounded (s : Multiset ℂ) (hs : s.card ≤ 4) (u : ℕ → ℚ) (hshape : OnePair s)
    (hf : aeval forward (s.map fun z => X - C z).prod (fun n => (u n : ℂ)) = 0) :
    ∃ d ≤ s.card, LowRank (fun n => u (n+d)) := by
  classical
  by_cases hz : 0 ∈ s
  · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.map_cons, Multiset.prod_cons, map_zero, sub_zero, mul_comm, map_mul,
      mul_apply_eq_comp, aeval_X] at hf
    obtain ⟨d, hd, hv⟩ :=
      strip_bounded t (by simp at hs; omega) (fun n => u (n+1)) (drop_zero hshape) hf
    exact ⟨d+1, by rw [Multiset.card_cons]; omega, hv⟩
  exact ⟨0, Nat.zero_le _, lowRank_of_annihilated s hs u hshape hz hf⟩
termination_by s.card
decreasing_by
  simp_all only [Multiset.card_cons]
  omega


theorem orderFour_bounded (x : Complexity.Input) (hd : x.E.order ≤ 4)
    (ha : Complexity.Admissible x) : LowRank (fun n => x.seq (n + x.E.order)) := by
  rcases ha with hp | hz
  · let p := x.E.charPoly.map (algebraMap ℚ ℂ)
    have hf : aeval forward p (fun n => (x.seq n : ℂ)) = 0 :=
      solution_annihilated x.E x.seq x.solves
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic x.E).map _)] at hf
    have hl : p.roots.card ≤ x.E.order :=
      (Polynomial.card_roots_map_le_natDegree x.E.charPoly).trans (charPoly_degree_le x.E)
    obtain ⟨d,h,hg⟩ := strip_bounded p.roots (hl.trans hd) x.seq hp hf
    have he := hg.shift (x.E.order - d)
    simpa only [Nat.add_assoc, Nat.sub_add_cancel (h.trans hl)] using he
  · rw [hz]
    exact fun _ => ⟨[],0,1,1,by simp [rank],Or.inl rfl,norm_one,norm_one,by simp [evaluate]⟩

end Recurrence.Decomposition

namespace Recurrence.Complexity
open Decomposition FromRecurrence RealModes

private theorem bounded_parity {x : Input} (h : LowRank (fun n => x.seq (n+x.E.order))) (r : ℕ) :
    ∃ m : Model, rank m.a ≤ 41 ∧ ∀ k, x.seq (2*k+r+x.E.order) < 0 ↔ m.eval k < 0 := by
  obtain ⟨ms,b,η,ω,hr,hb,he,hw,hk⟩ := h r
  refine ⟨⟨ms, b, -Tail.turns ω, Tail.turns η, hb⟩, hr, fun k => ?_⟩
  specialize hk k
  rw [Tail.unit_phase_wave he hw] at hk
  exact hk

theorem bounded_models (x : Input) (hd : x.E.order ≤ 4) (ha : Admissible x) :
    ∃ e o : Model, rank e.a ≤ 41 ∧ rank o.a ≤ 41 ∧ Represents x.seq x.E.order e o := by
  have h := orderFour_bounded x hd ha
  obtain ⟨e,her,he⟩ := bounded_parity h 0
  obtain ⟨o,hor,ho⟩ := bounded_parity h 1
  exact ⟨e,o,her,hor,he,ho⟩

end Recurrence.Complexity
