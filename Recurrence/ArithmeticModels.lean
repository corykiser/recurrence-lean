import Recurrence.Complexity
import Recurrence.AlgebraicParity
import Recurrence.ProjectionHeight
import Recurrence.ModelData
import Recurrence.ModulusLimit

/-!
# Constructing arithmetic models from the recurrence

Shift by the full input order, eliminating zero roots without testing
the initial signs. The two parities are handled uniformly. The case of
a vanishing complex amplitude uses the purely real normalization.
-/
namespace Recurrence.Effective
open Complexity OrderFour FromRecurrence RealModes

open Filter
open scoped Topology

/-- Any nonzero limit of the polynomial-exponential part of a
rotating model forces a real characteristic root of the same modulus. -/
def HasRealMatch (x : Input) (m : Model) : Prop :=
  m.b = 1 → ∀ ℓ : ℝ, ℓ ≠ 0 → Tendsto (evaluate m.a) atTop (𝓝 ℓ) →
    ∃ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z.im ≠ 0 ∧
      m.α = -Tail.turns (step z) ∧
      ∃ r : ℝ, (r : ℂ) ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots ∧ ‖z‖ = |r|

variable {x : Input} {n a : ℕ} {f : ℕ → ℝ}

private theorem real_model (h : ASplit x 500 4 f n) (hn : n ≤ 41) (ha : a ≤ 1)
    (he : ∀ i, (x.seq (i+x.E.order) : ℝ) = f i) :
    ∃ m : Model, ModelData x 600 m ∧ HasRealMatch x m ∧ ∀ k, x.seq (2*k+a+x.E.order) < 0 ↔ m.eval k < 0 := by
  have ho : ExprBound x {0,0} 500 ((1:ℝ):ℂ) := by rw [Complex.ofReal_one]; exact .one
  obtain ⟨ms, hm, ⟨r⟩⟩ := h.parity hn ha one_ne_zero ho ho
  refine ⟨⟨ms,0,0,0,.inl rfl⟩, .real rfl r, fun h => (zero_ne_one h).elim, fun k => ?_⟩
  have he' : x.seq (2*k+a+x.E.order) < 0 ↔ f (2*k+a) < 0 := by
    rw [← he]; exact_mod_cast Iff.rfl
  simp only [he', Model.eval, hm, one_pow, mul_one, div_one, zero_mul, sub_zero]

private theorem pair_model {z c : ℂ} (h : ASplit x 500 4 f n) (hn : n ≤ 41)
    (ha : a ≤ 1) (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) (hz0 : z ≠ 0)
    (hc : ExprBound x ∅ 16 c) (he : ∀ i, (x.seq (i+x.E.order) : ℝ) = f i + pair c z i)
    (hi : z.im ≠ 0)
    (match_root : ∀ ℓ : ℝ, ℓ ≠ 0 → c ≠ 0 →
      Tendsto (fun k : ℕ => f (2*k+a) / (2 * ‖c‖ * ‖z‖^(2*k+a))) atTop (𝓝 ℓ) →
      ∃ r : ℝ, (r : ℂ) ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots ∧ ‖z‖ = |r|) :
    ∃ m : Model, ModelData x 600 m ∧ HasRealMatch x m ∧ ∀ k, x.seq (2*k+a+x.E.order) < 0 ↔ m.eval k < 0 := by
  by_cases hc0 : c = 0
  · exact real_model h hn ha (fun i => by simpa [hc0, pair] using he i)
  have hc' : ExprBound x {z,c} 16 c := hc.enlarge (Set.empty_subset _)
  have hb : ExprBound x {z,c} 500 ((2 * ‖c‖ : ℝ):ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact (ExprBound.two.mul (hc'.norm (by simp))).mono (by decide)
  have hr : ExprBound x {z,c} 500 (‖z‖:ℂ) :=
    ((ExprBound.root hz).norm (by simp)).mono (by decide)
  obtain ⟨ms, hm, ⟨r⟩⟩ := h.parity hn ha (norm_ne_zero_iff.mpr hz0) hb hr
  refine ⟨⟨ms,1,-Tail.turns (step z),Tail.turns (offset c z a),.inr rfl⟩,
    .pair ha hz hz0 hc0 (hc.mono (by decide)) rfl rfl rfl r, ?_, pair_sign hc0 hz0 he a ms hm⟩
  intro _ ℓ hl ht
  exact ⟨z,hz,hi,rfl,match_root ℓ hl hc0 (ht.congr' (Eventually.of_forall hm))⟩

theorem arithmetic_models_supported (x : Input) (hd : x.E.order ≤ 4) (ha : Admissible x)
    (hx : x.seq ≠ 0) : ∃ e o : Model, Represents x.seq x.E.order e o ∧
    ModelData x 600 e ∧ ModelData x 600 o ∧ HasRealMatch x e ∧ HasRealMatch x o := by
  have make : ∀ a : ℕ, a ≤ 1 → ∃ m : Model, ModelData x 600 m ∧ HasRealMatch x m ∧
      ∀ k, x.seq (2*k+a+x.E.order) < 0 ↔ m.eval k < 0 := by
    intro a h
    rcases ha.resolve_right hx with hr | ⟨z,hi,s,hs,hr⟩
    · obtain ⟨t,ht,hn,hw,hf⟩ := real_shifted x hd hr
      obtain ⟨n,hcount,hsplit⟩ := algebraic_split x t _ ht hn hw hf
        (fun i hi => (ExprBound.seq _ (by omega)).mono (by decide))
      apply real_model hsplit hcount h
      intro i
      exact (Complex.ratCast_re _).symm
    · have hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots := by
        rw [hs]; exact Multiset.mem_cons_self _ _
      have hz0 : z ≠ 0 := by rintro rfl; exact hi rfl
      obtain ⟨t,c,g,ht,hn,hsub,hw,hc,hf,he,hg⟩ := project_shifted_pair_supported x hd hs hi hr
      obtain ⟨n,hcount,hsplit⟩ := algebraic_split x t g (by omega) hn hw hf hg
      refine pair_model hsplit hcount h hz hz0 hc he hi ?_
      intro ℓ hl hc0 hlim
      obtain ⟨r,hr',heq⟩ := real_root_of_parity_limit t (fun w h => (hw w h).1) g hf a
        (2*‖c‖) ‖z‖ (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hc0))
        (norm_pos_iff.mpr hz0) hl hlim
      refine ⟨r,?_,heq⟩
      rw [hs]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (hsub _ hr'))
  obtain ⟨e,he,me,se⟩ := make 0 (by decide)
  obtain ⟨o,ho,mo,so⟩ := make 1 le_rfl
  exact ⟨e,o,⟨se,so⟩,he,ho,me,mo⟩

theorem arithmetic_models (x : Input) (hd : x.E.order ≤ 4) (ha : Admissible x)
    (hx : x.seq ≠ 0) : ∃ e o : Model, Represents x.seq x.E.order e o ∧
    ModelData x 600 e ∧ ModelData x 600 o := by
  obtain ⟨e,o,hr,he,ho,_⟩ := arithmetic_models_supported x hd ha hx
  exact ⟨e,o,hr,he,ho⟩

end Recurrence.Effective
