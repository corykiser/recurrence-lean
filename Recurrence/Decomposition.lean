import Recurrence.OrderFour
import Recurrence.RealModes
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp

/-!
# From rational recurrence solutions to positive-base sums with an optional phase

The construction below works with arbitrary multiplicities among nonzero
real roots. Binomial sequences provide explicit antiderivatives of shift
factors. A simple nonreal pair is removed by eigenprojection.
-/

noncomputable section

namespace Recurrence.Decomposition

open Polynomial OrderFour RealModes
open scoped ComplexConjugate

def atom (x c : ℝ) (j n : ℕ) : ℝ := c * x ^ n * n.choose j

/-- Finite sums in the binomial polynomial basis, before splitting parity. -/
inductive RealForm : (ℕ → ℝ) → Prop where
  | zero : RealForm 0
  | term (x c : ℝ) (h : x ≠ 0) (j : ℕ) : RealForm (atom x c j)
  | add {f g} : RealForm f → RealForm g → RealForm (f + g)

private theorem diff_add (x : ℝ) (f g : ℕ → ℝ) :
    diff x (f + g) = diff x f + diff x g := by
  funext n
  simp only [diff, Pi.add_apply]
  ring

private theorem integrate_atom (x b : ℝ) (hx : x ≠ 0) (j : ℕ) (c : ℝ) :
    ∃ f, RealForm f ∧ diff b f = atom x c j := by
  by_cases he : x = b
  · subst b
    refine ⟨atom x (c / x) (j+1), .term _ _ hx _, ?_⟩
    funext n
    simp only [diff, atom, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    field_simp
    ring
  have hn := sub_ne_zero.mpr he
  induction j generalizing c with
  | zero =>
    refine ⟨atom x (c / (x-b)) 0, .term _ _ hx _, ?_⟩
    funext n
    simp only [diff, atom, Nat.choose_zero_right, Nat.cast_one, pow_succ]
    field_simp
  | succ j ih =>
    obtain ⟨g, hg, hd⟩ := ih (-(c / (x-b) * x))
    refine ⟨atom x (c / (x-b)) (j+1) + g, .add (.term _ _ hx _) hg, ?_⟩
    rw [diff_add, hd]
    funext n
    simp only [diff, atom, Nat.choose_succ_succ, Nat.cast_add, pow_succ, Pi.add_apply]
    field_simp
    ring

private theorem integrate (b : ℝ) {g : ℕ → ℝ} (hg : RealForm g) :
    ∃ f, RealForm f ∧ diff b f = g := by
  induction hg with
  | zero =>
    exact ⟨0, .zero, by funext n; simp [diff]⟩
  | term x c h j => exact integrate_atom x b h j c
  | add h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u, hu, hdu⟩ := ih₁
    obtain ⟨v, hv, hdv⟩ := ih₂
    exact ⟨u+v, .add hu hv, by rw [diff_add, hdu, hdv]⟩

private theorem recover_real {b : ℝ} (hb : b ≠ 0) {f : ℕ → ℝ}
    (h : RealForm (diff b f)) : RealForm f := by
  obtain ⟨g, hg, hd⟩ := integrate b h
  have he : f = atom b (f 0 - g 0) 0 + g := by
    funext n
    simp only [atom, Nat.choose_zero_right, Nat.cast_one, mul_one, Pi.add_apply]
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := congrFun hd n
      simp only [diff] at hh
      rw [pow_succ]
      rw [ih] at hh
      linear_combination -hh
  rw [he]
  exact .add (.term _ _ hb _) hg

/-- An arbitrary real-root factorization gives a real exponential sum.
The no-zero-root condition here excludes finite transients. -/
theorem real_form (s : Multiset ℂ) (hr : ∀ z ∈ s, z.im = 0)
    (hn : (0 : ℂ) ∉ s) (f : ℕ → ℂ)
    (hf : aeval forward (s.map fun z => X - C z).prod f = 0) :
    RealForm (fun n => (f n).re) := by
  induction s using Multiset.induction_on generalizing f with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at hf
    rw [hf]
    exact .zero
  | cons z s ih =>
    have hi := hr z (Multiset.mem_cons_self _ _)
    have hne : z.re ≠ 0 := by
      intro hre
      exact hn (Multiset.mem_cons.mpr (Or.inl (Complex.ext hre hi).symm))
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, mul_apply_eq_comp] at hf
    have h := ih (fun x hx => hr x (Multiset.mem_cons_of_mem hx))
      (fun hx => hn (Multiset.mem_cons_of_mem hx)) _ hf
    apply recover_real hne
    simpa only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, hi, zero_mul, sub_zero] using! h

/-- Every parity subsequence, optionally rescaled by d ⋅ ρⁿ, is a sum of
positive-base modes in exactly the representation used for sign recovery. -/
theorem RealForm.parity {f : ℕ → ℝ} (hf : RealForm f) (a : ℕ) (d ρ : ℝ)
    (hρ : ρ ≠ 0) :
    ∃ ms : List Mode, ∀ k : ℕ, evaluate ms k = f (2*k+a) / (d * ρ ^ (2*k+a)) := by
  induction hf with
  | zero => exact ⟨[], by intro k; simp [evaluate]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨ms, hm⟩ := ih₁
    obtain ⟨ns, hn⟩ := ih₂
    have happ (ts : List Mode) (i : ℕ) :
        evaluate (ts ++ ns) i = evaluate ts i + evaluate ns i := by
      induction ts with
      | nil => simp [evaluate]
      | cons t ts ih => simp only [List.cons_append, evaluate, Pi.add_apply, ih, add_assoc]
    exact ⟨ms ++ ns, by intro k; rw [happ, hm, hn, Pi.add_apply, add_div]⟩
  | term x c hx j =>
    let m : Mode := ⟨(x/ρ)^2, sq_pos_of_ne_zero (div_ne_zero hx hρ),
      C (c / d * (x/ρ)^a / (j.factorial : ℝ)) *
        (descPochhammer ℝ j).comp (C 2 * X + C (a : ℝ))⟩
    refine ⟨[m], fun k => ?_⟩
    simp only [evaluate, Pi.add_apply, Pi.zero_apply, add_zero, Mode.eval, m, eval_mul, eval_C,
      eval_comp, eval_add, eval_X, atom, Nat.cast_choose_eq_descPochhammer_div ℝ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [← pow_mul, pow_add x, pow_add ρ, div_pow, div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring


/-! ## Projection away from a simple pair -/

private theorem geometric (p : ℂ[X]) (z c : ℂ) (n : ℕ) :
    aeval forward p (fun j => c * z ^ j) n = p.eval z * (c * z ^ n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, eval_add, add_mul]
  | monomial k b =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Pi.smul_apply, smul_eq_mul, forward_pow, eval_monomial, pow_add]
    ring

theorem project (p : ℂ[X]) (z : ℂ) (hz : p.eval z ≠ 0)
    (f : ℕ → ℂ) (hf : aeval forward ((X - C z) * p) f = 0) :
    ∃ (c : ℂ) (g : ℕ → ℂ), aeval forward p g = 0 ∧ ∀ n, f n = g n + c * z ^ n := by
  let v := aeval forward p f
  have hv (n : ℕ) : v n = v 0 * z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C,
        LinearMap.sub_apply, Module.algebraMap_end_apply] at hf
      have h : v (n+1) - z * v n = 0 := congrFun hf n
      rw [sub_eq_zero.mp h, ih, pow_succ]
      ring
  let c := v 0 / p.eval z
  refine ⟨c, f - (fun j => c * z ^ j), ?_, fun n => (sub_add_cancel (f n) (c * z ^ n)).symm⟩
  rw [map_sub, sub_eq_zero]
  funext n
  rw [geometric, ← mul_assoc, show p.eval z * c = v 0 from mul_div_cancel₀ _ hz]
  exact hv n

theorem product_eval_ne {s : Multiset ℂ} {z : ℂ} (hz : z ∉ s) :
    (s.map fun w => X - C w).prod.eval z ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (fun h => hz (Multiset.mem_cons.mpr (.inl h))))
      (ih fun h => hz (Multiset.mem_cons_of_mem h))

theorem combine_pair (d e z : ℂ) (n : ℕ) :
    pair ((d + conj e) / 2) z n = (d * z ^ n).re + (e * conj z ^ n).re := by
  have h : (2 : ℂ) * ((d + conj e) / 2 * z ^ n) =
      d * z ^ n + conj (e * conj z ^ n) := by
    rw [map_mul, map_pow, Complex.conj_conj]
    ring
  rw [pair_formula]
  have hh := congrArg Complex.re h
  rw [Complex.add_re, Complex.conj_re, Complex.mul_re (2 : ℂ)] at hh
  simpa using hh

/-- The real part of any solution annihilated by the roots in a `OnePair`
multiset is a finite real exponential polynomial plus a simple pair.
A zero amplitude covers the purely real branch. -/
theorem decompose (s : Multiset ℂ) (hshape : OnePair s) (hn : (0 : ℂ) ∉ s)
    (f : ℕ → ℂ) (hf : aeval forward (s.map fun z => X - C z).prod f = 0) :
    ∃ (g : ℕ → ℝ) (c z : ℂ), RealForm g ∧ z ≠ 0 ∧
      ∀ n : ℕ, (f n).re = g n + pair c z n := by
  rcases hshape with hr | ⟨z, hi, t, rfl, ht⟩
  · exact ⟨_, 0, 1, real_form s hr hn f hf, one_ne_zero,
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
  refine ⟨_, (d + conj e)/2, z, real_form t ht ht0 w hw, hz, fun n => ?_⟩
  rw [hv', hw', Complex.add_re, Complex.add_re, combine_pair]
  ring


/-- On either parity class, use the same positive-base modes as in the
finite search and a unit complex step. Amplitude zero covers real modes alone. -/
def Normalized (u : ℕ → ℚ) : Prop :=
  ∀ a : ℕ, ∃ (ms : List Mode) (b : ℝ) (η ω : ℂ),
    (b = 0 ∨ b = 1) ∧ ‖η‖ = 1 ∧ ‖ω‖ = 1 ∧
    ∀ k : ℕ, u (2*k+a) < 0 ↔ evaluate ms k - b * (η * ω^k).re < 0

/-- Sign representation directly from a supplied factored annihilator. -/
theorem normalized_of_annihilated (s : Multiset ℂ) (u : ℕ → ℚ)
    (hshape : OnePair s) (hzero : 0 ∉ s)
    (hf : aeval forward (s.map fun z => X - C z).prod (fun n => (u n : ℂ)) = 0) :
    Normalized u := by
  obtain ⟨g, c, z, hg, hz, hu'⟩ := decompose s hshape hzero (fun n => (u n : ℂ)) hf
  have eq (n : ℕ) : u n < 0 ↔ g n + pair c z n < 0 := by
    rw [← hu' n, Complex.ratCast_re]
    exact_mod_cast Iff.rfl
  intro a
  by_cases hc : c = 0
  · obtain ⟨ms, hm⟩ := hg.parity a 1 1 one_ne_zero
    refine ⟨ms, 0, 1, 1, Or.inl rfl, norm_one, norm_one, fun k => ?_⟩
    rw [eq, hm]
    simp [hc, pair]
  obtain ⟨ms, hm⟩ := hg.parity a (2 * ‖c‖) ‖z‖ (norm_ne_zero_iff.mpr hz)
  obtain ⟨ho, hs⟩ := phase_units hc hz a
  refine ⟨ms, 1, offset c z a, step z, Or.inr rfl, ho, hs, fun k => ?_⟩
  have hd : 0 < 2 * ‖c‖ * ‖z‖ ^ (2 * k + a) :=
    mul_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hc)) (pow_pos (norm_pos_iff.mpr hz) _)
  rw [eq, hm, phase_formula, pair_formula, one_mul, sub_neg_eq_add]
  rw [show ∀ x : ℝ, x / (‖c‖ * ‖z‖ ^ (2 * k + a)) =
      2 * x / (2 * ‖c‖ * ‖z‖ ^ (2 * k + a)) by
    intro x
    rw [mul_assoc (2 : ℝ) ‖c‖, mul_div_mul_left _ _ two_ne_zero]]
  rw [← add_div, div_lt_iff₀ hd, zero_mul]

/-- Full sign-preserving reduction from the rational input given its
spectral restriction. No bound on the order or on real multiplicities is
needed. The representation is existential, with no complexity claim. -/
theorem onePair_normalized (E : LinearRecurrence ℚ) (u : ℕ → ℚ) (hu : E.IsSolution u)
    (hshape : OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots)
    (hzero : 0 ∉ (E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    Normalized u := by
  let p := E.charPoly.map (algebraMap ℚ ℂ)
  have hf : aeval forward p (fun n => (u n : ℂ)) = 0 := solution_annihilated E u hu
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic E).map _)] at hf
  exact normalized_of_annihilated p.roots u hshape hzero hf

/-- A rational recurrence of order at most four with no zero roots either
fails the spectral restriction and is a nonzero sequence with a negative term,
or admits a parity-by-parity normalized sign representation. -/
theorem orderFour_normalized (E : LinearRecurrence ℚ) (u : ℕ → ℚ)
    (horder : E.order ≤ 4) (hu : E.IsSolution u)
    (hzero : 0 ∉ (E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    (¬ OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots ∧ u ≠ 0 ∧ ∃ n, u n < 0) ∨
    Normalized u := by
  by_cases hu0 : u = 0
  · right
    subst u
    intro a
    exact ⟨[], 0, 1, 1, Or.inl rfl, norm_one, norm_one, by simp [evaluate]⟩
  by_cases hp : OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots
  · exact Or.inr (onePair_normalized E u hu hp hzero)
  exact Or.inl ⟨hp, hu0, (orderFour_reduction E u horder hu hu0).resolve_left hp⟩

end Recurrence.Decomposition
