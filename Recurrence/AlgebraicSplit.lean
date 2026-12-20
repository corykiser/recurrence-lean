import Recurrence.BoundedForm
import Recurrence.ExpressionHeight

/-!
# Algebraic control of the real binomial decomposition

A forward difference removes one real root. Integrating its binomial
atoms introduces either one division or a sequence of divisions by
the difference of two distinct bases. The index and rank bounds track
the depth of these operations, including the correction at index zero.
-/

namespace Recurrence.Effective

open Polynomial OrderFour Decomposition Complexity

/-- A real binomial expansion with an expression-depth bound on each
base and coefficient, an index bound, and an exact total rank. -/
inductive ASplit (x : Input) (D d : ℕ) : (ℕ → ℝ) → ℕ → Prop where
  | zero : ASplit x D d 0 0
  | term (b c : ℝ) (hb : b ≠ 0) (j : ℕ) (hj : j < d)
      (hb' : ExprBound x ∅ D (b : ℂ)) (hc' : ExprBound x ∅ D (c : ℂ)) :
      ASplit x D d (atom b c j) (j+1)
  | add {f g n m} : ASplit x D d f n → ASplit x D d g m → ASplit x D d (f + g) (n + m)

open RealModes

variable {x : Input} {D d : ℕ}

/-- Increase either budget without altering the represented function or rank. -/
theorem ASplit.mono {D' d' n : ℕ} {f : ℕ → ℝ} (h : ASplit x D d f n)
    (hD : D ≤ D') (hd : d ≤ d') : ASplit x D' d' f n := by
  induction h with
  | zero => exact .zero
  | term b c hb j hj h₁ h₂ =>
    exact .term b c hb j (hj.trans_le hd) (h₁.mono hD) (h₂.mono hD)
  | add _ _ h₁ h₂ => exact .add h₁ h₂

/-- Rank-zero summands can be nested arbitrarily. Discard them before
charging one addition to the rank of each genuine summand. -/
private theorem at_zero {n : ℕ} {f : ℕ → ℝ} (h : ASplit x D d f n) :
    (n = 0 → f 0 = 0) ∧ ExprBound x ∅ (D+n) (f 0 : ℂ) := by
  induction h with
  | zero => exact ⟨fun _ => rfl, by simpa using (ExprBound.zero (x := x) (S := ∅) (d := D))⟩
  | term b c hb j hj h₁ h₂ =>
    refine ⟨by omega, ?_⟩
    cases j with
    | zero => simpa [atom] using h₂.mono (Nat.le_succ D)
    | succ j => simp [atom, ExprBound.zero]
  | @add f g n m _ _ h₁ h₂ =>
    simp only [Pi.add_apply, Complex.ofReal_add]
    refine ⟨fun h => by rw [h₁.1 (by omega), h₂.1 (by omega), add_zero], ?_⟩
    by_cases hn : n = 0
    · rw [h₁.1 hn, Complex.ofReal_zero, zero_add]
      exact h₂.2.mono (by omega)
    by_cases hm : m = 0
    · rw [h₂.1 hm, Complex.ofReal_zero, add_zero]
      exact h₁.2.mono (by omega)
    exact ((h₁.2.mono (show D+n ≤ D+(n+m)-1 by omega)).add
      (h₂.2.mono (by omega))).mono (by omega)

private theorem algebraic_diff_add (x : ℝ) (f g : ℕ → ℝ) :
    diff x (f + g) = diff x f + diff x g := by
  funext n
  simp only [diff, Pi.add_apply]
  ring

private theorem integrate_atom (u b : ℝ) (hu : u ≠ 0) (j : ℕ) (hj : j < d)
    (c : ℝ) (hu' : ExprBound x ∅ D (u : ℂ)) (hb : ExprBound x ∅ D (b : ℂ))
    (hc : ExprBound x ∅ D (c : ℂ)) :
    ∃ (f : ℕ → ℝ) (n : ℕ), ASplit x (D + 3*(j+1)) (d+1) f n ∧
      n ≤ (d+1)*(j+1) ∧ diff b f = atom u c j := by
  by_cases he : u = b
  · subst b
    have hcoef : ExprBound x ∅ (D+1) ((c/u : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      exact hc.div hu'
    refine ⟨atom u (c/u) (j+1), _, .term _ _ hu _ (by omega)
      (hu'.mono (by omega)) (hcoef.mono (by omega)), ?_, ?_⟩
    · exact le_trans (by omega : j+1+1 ≤ d+1) (Nat.le_mul_of_pos_right _ (by omega))
    funext n
    simp only [diff, atom, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    field_simp
    ring
  have hn := sub_ne_zero.mpr he
  induction j generalizing c D with
  | zero =>
    have hcoef : ExprBound x ∅ (D+2) ((c/(u-b) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_sub]
      exact (hc.mono (Nat.le_succ D)).div (hu'.sub hb)
    refine ⟨atom u (c / (u-b)) 0, _, .term _ _ hu _ (by omega)
      (hu'.mono (by omega)) (hcoef.mono (by omega)), by simp, ?_⟩
    funext n
    simp only [diff, atom, Nat.choose_zero_right, Nat.cast_one, pow_succ]
    field_simp
  | succ j ih =>
    have hcoef : ExprBound x ∅ (D+2) ((c/(u-b) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_sub]
      exact (hc.mono (Nat.le_succ D)).div (hu'.sub hb)
    have hrec : ExprBound x ∅ (D+3) ((-(c/(u-b)*u) : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg, Complex.ofReal_mul]
      exact (hcoef.mul (hu'.mono (by omega))).neg
    obtain ⟨g, m, hg, hm, hd⟩ := ih (D := D+3) (by omega) _ (hu'.mono (by omega))
      (hb.mono (by omega)) hrec
    refine ⟨atom u (c / (u-b)) (j+1) + g, _, .add
      (.term _ _ hu _ (by omega) (hu'.mono (by omega)) (hcoef.mono (by omega)))
      (hg.mono (by omega) le_rfl), ?_, ?_⟩
    · rw [Nat.mul_succ (d+1) (j+1)]
      omega
    rw [algebraic_diff_add, hd]
    funext n
    simp only [diff, atom, Nat.choose_succ_succ, Nat.cast_add, pow_succ, Pi.add_apply]
    field_simp
    ring

private theorem integrate {n : ℕ} {b : ℝ} (hb : ExprBound x ∅ D (b : ℂ))
    {g : ℕ → ℝ} (hg : ASplit x D d g n) :
    ∃ (f : ℕ → ℝ) (m : ℕ), ASplit x (D+3*d) (d+1) f m ∧
      m ≤ (d+1)*n ∧ diff b f = g := by
  induction hg with
  | zero => exact ⟨0, 0, .zero, Nat.zero_le _, by funext i; simp [diff]⟩
  | term u c hu j hj hu' hc =>
    obtain ⟨f, m, hf, hm, hd⟩ := integrate_atom u b hu j hj c hu' hb hc
    exact ⟨f, m, hf.mono (by omega) le_rfl, hm, hd⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨u, m, hu, hm, hdu⟩ := ih₁
    obtain ⟨v, k, hv, hk, hdv⟩ := ih₂
    exact ⟨u+v, m+k, .add hu hv, by rw [Nat.mul_add]; exact Nat.add_le_add hm hk,
      by rw [algebraic_diff_add, hdu, hdv]⟩

private theorem recover {b : ℝ} {f : ℕ → ℝ} (hd : d+1 ≤ 4)
    (hb : b ≠ 0) (hb' : ExprBound x ∅ D (b : ℂ))
    (hf : ExprBound x ∅ D (f 0 : ℂ))
    (h : ∃ n ≤ cap d, ASplit x D d (diff b f) n) :
    ∃ n ≤ cap (d+1), ASplit x (D+62) (d+1) f n := by
  obtain ⟨m,hm,ht⟩ := h
  obtain ⟨g,n,hg,hn,heq⟩ := integrate hb' ht
  have he : f = atom b (f 0 - g 0) 0 + g := by
    funext i
    simp only [atom, Nat.choose_zero_right, Nat.cast_one, mul_one, Pi.add_apply]
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := congrFun heq i
      simp only [diff] at hh
      rw [pow_succ]
      rw [ih] at hh
      linear_combination -hh
  have hn' : 1+n ≤ cap (d+1) :=
    Nat.add_le_add_left (hn.trans (Nat.mul_le_mul_left _ hm)) 1
  have hcap : 1+n ≤ 41 := hn'.trans ((cap_mono hd).trans_eq cap_four)
  have hc : ExprBound x ∅ (D+62) ((f 0 - g 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub]
    exact ((hf.mono (show D ≤ D+3*d+n by omega)).sub (at_zero hg).2).mono (by omega)
  rw [he]
  exact ⟨1+n, hn', .add (.term _ _ hb _ (Nat.succ_pos _) (hb'.mono (by omega)) hc)
    (hg.mono (by omega) le_rfl)⟩

/-- Removing a factor costs two operations. Reconstructing that factor
costs at most 62 more, including the initial-value correction. -/
private theorem split_aux (t : Multiset ℂ) (g : ℕ → ℂ) (ht : t.card ≤ 4)
    (hn : 0 ∉ t) (hr : ∀ w ∈ t, w.im = 0 ∧ ExprBound x ∅ 0 w)
    (hf : aeval forward (t.map fun r => X - C r).prod g = 0)
    (hg : ∀ n < t.card, ExprBound x ∅ D (g n)) :
    ∃ n ≤ cap t.card, ASplit x (D + 64*t.card) t.card (fun i => (g i).re) n := by
  induction t using Multiset.induction_on generalizing g D with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at hf
    rw [hf]
    exact ⟨0, Nat.zero_le _, .zero⟩
  | cons z t ih =>
    obtain ⟨hi, hz⟩ := hr z (Multiset.mem_cons_self _ _)
    have hne : z.re ≠ 0 := by
      intro hre
      exact hn (Multiset.mem_cons.mpr (Or.inl (Complex.ext hre hi).symm))
    rw [Multiset.card_cons] at ht hg ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, mul_apply_eq_comp] at hf
    let u := aeval forward (X - C z) g
    have hu (i : ℕ) : u i = g (i+1) - z * g i := by
      simp only [u, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
      rfl
    have hu' (i : ℕ) (h : i < t.card) : ExprBound x ∅ (D+2) (u i) := by
      rw [hu]
      exact ((hg _ (by omega)).mono (Nat.le_succ D)).sub
        ((hz.mono (Nat.zero_le D)).mul (hg _ (by omega)))
    have h := ih (D := D+2) u (by omega) (fun hw => hn (Multiset.mem_cons_of_mem hw))
      (fun w hw => hr w (Multiset.mem_cons_of_mem hw)) hf hu'
    have he : (fun i => (u i).re) = diff z.re (fun i => (g i).re) := by
      funext i
      simp only [hu, Complex.sub_re, Complex.mul_re, hi, zero_mul, sub_zero, diff]
    rw [he] at h
    have hrec := recover ht hne (hz.re.mono (by omega))
      ((hg 0 (Nat.succ_pos _)).re.mono (by omega)) h
    rwa [show D+2+64*t.card+62 = D+64*(t.card+1) by omega] at hrec

/-- The first four values and the remaining real roots suffice for a
uniform rank and expression-depth bound. Repeated roots are allowed. -/
theorem algebraic_split (x : Input) (t : Multiset ℂ) (g : ℕ → ℂ) (ht : t.card ≤ 4)
    (hn : 0 ∉ t) (hr : ∀ w ∈ t, w.im = 0 ∧ ExprBound x ∅ 0 w)
    (hf : aeval forward (t.map fun r => X - C r).prod g = 0)
    (hg : ∀ n ≤ 3, ExprBound x ∅ 16 (g n)) :
    ∃ n ≤ 41, ASplit x 500 4 (fun i => (g i).re) n := by
  obtain ⟨n, hn', hs⟩ := split_aux t g ht hn hr hf (fun i hi => hg i (by omega))
  exact ⟨n, hn'.trans ((cap_mono ht).trans_eq cap_four), hs.mono (by omega) ht⟩

end Recurrence.Effective
