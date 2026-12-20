import Recurrence.Decomposition
import Recurrence.Numerator

/-!
# A uniform rank bound for the parity representations

Each binomial atom of index j costs j+1. Integrating a single positive or
negative real shift factor raises the maximum index by at most one, and
may replace one atom by several lower-index atoms. We count all of them,
including repeated bases or zero coefficients. The bound below is useful
when the order is bounded. It grows faster than a polynomial in the order.
-/

noncomputable section
namespace Recurrence.Decomposition

open Polynomial OrderFour RealModes

/-- A binomial-basis decomposition with an index cap and an exact total cost. -/
inductive Split (d : ℕ) : (ℕ → ℝ) → ℕ → Prop where
  | zero : Split d 0 0
  | term (x c : ℝ) (hx : x ≠ 0) (j : ℕ) (hj : j < d) : Split d (atom x c j) (j+1)
  | add {f g n m} : Split d f n → Split d g m → Split d (f + g) (n + m)

/-- An upper bound for the full decomposition without collecting like terms. -/
def cap : ℕ → ℕ
  | 0 => 0
  | d+1 => 1 + (d+1) * cap d

theorem cap_mono : Monotone cap := by
  apply monotone_nat_of_le_succ
  intro d
  change cap d ≤ 1 + (d+1)*cap d
  rw [Nat.succ_mul]
  omega

theorem cap_four : cap 4 = 41 := rfl

def BReal (d : ℕ) (f : ℕ → ℝ) : Prop := ∃ n ≤ cap d, Split d f n

theorem BReal.zero (d : ℕ) : BReal d 0 := ⟨0, Nat.zero_le _, .zero⟩

private theorem split_diff_add (x : ℝ) (f g : ℕ → ℝ) :
    diff x (f + g) = diff x f + diff x g := by
  funext n
  simp only [diff, Pi.add_apply]
  ring

private theorem split_integrate_atom {d : ℕ} (x b : ℝ) (hx : x ≠ 0)
    (j : ℕ) (hj : j < d) (c : ℝ) :
    ∃ (f : ℕ → ℝ) (n : ℕ), Split (d+1) f n ∧ n ≤ (d+1)*(j+1) ∧
      diff b f = atom x c j := by
  by_cases he : x = b
  · subst b
    refine ⟨atom x (c / x) (j+1), _, .term _ _ hx _ (by omega), ?_, ?_⟩
    · exact le_trans (by omega : j+1+1 ≤ d+1) (Nat.le_mul_of_pos_right _ (by omega))
    funext n
    simp only [diff, atom, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    field_simp
    ring
  have hn := sub_ne_zero.mpr he
  induction j generalizing c with
  | zero =>
    refine ⟨atom x (c / (x-b)) 0, _, .term _ _ hx _ (by omega), by simp, ?_⟩
    funext n
    simp only [diff, atom, Nat.choose_zero_right, Nat.cast_one, pow_succ]
    field_simp
  | succ j ih =>
    obtain ⟨g, m, hg, hm, hd⟩ := ih (by omega) (-(c / (x-b) * x))
    refine ⟨atom x (c / (x-b)) (j+1) + g, _, .add (.term _ _ hx _ (by omega)) hg, ?_, ?_⟩
    · rw [Nat.mul_succ (d+1) (j+1)]
      omega
    rw [split_diff_add, hd]
    funext n
    simp only [diff, atom, Nat.choose_succ_succ, Nat.cast_add, pow_succ, Pi.add_apply]
    field_simp
    ring

theorem Split.integrate {d n : ℕ} (b : ℝ) {g : ℕ → ℝ} (hg : Split d g n) :
    ∃ (f : ℕ → ℝ) (m : ℕ), Split (d+1) f m ∧ m ≤ (d+1)*n ∧ diff b f = g := by
  induction hg with
  | zero => exact ⟨0, 0, .zero, Nat.zero_le _, by funext i; simp [diff]⟩
  | term x c h j hj => exact split_integrate_atom x b h j hj c
  | add _ _ ih₁ ih₂ =>
    obtain ⟨u, m, hu, hm, hdu⟩ := ih₁
    obtain ⟨v, k, hv, hk, hdv⟩ := ih₂
    exact ⟨u+v, m+k, .add hu hv, by rw [Nat.mul_add]; exact Nat.add_le_add hm hk,
      by rw [split_diff_add, hdu, hdv]⟩

theorem BReal.recover {d : ℕ} {b : ℝ} (hb : b ≠ 0) {f : ℕ → ℝ}
    (h : BReal d (diff b f)) : BReal (d+1) f := by
  obtain ⟨m,hm,ht⟩ := h
  obtain ⟨g,n,hg,hn,hd⟩ := Split.integrate b ht
  have he : f = atom b (f 0 - g 0) 0 + g := by
    funext i
    simp only [atom, Nat.choose_zero_right, Nat.cast_one, mul_one, Pi.add_apply]
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := congrFun hd i
      simp only [diff] at hh
      rw [pow_succ]
      rw [ih] at hh
      linear_combination -hh
  rw [he]
  exact ⟨1+n, Nat.add_le_add_left (hn.trans (Nat.mul_le_mul_left _ hm)) 1,
    .add (.term _ _ hb _ (Nat.succ_pos _)) hg⟩

/-- Every nonzero-root real factorization supplies an explicit total rank cap. -/
theorem bounded_real_form (s : Multiset ℂ) (hr : ∀ z ∈ s, z.im = 0)
    (hn : (0 : ℂ) ∉ s) (f : ℕ → ℂ)
    (hf : aeval forward (s.map fun z => X - C z).prod f = 0) :
    BReal s.card (fun n => (f n).re) := by
  induction s using Multiset.induction_on generalizing f with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at hf
    rw [hf]
    exact BReal.zero _
  | cons z s ih =>
    have hi := hr z (Multiset.mem_cons_self _ _)
    have hne : z.re ≠ 0 := by
      intro hre
      exact hn (Multiset.mem_cons.mpr (Or.inl (Complex.ext hre hi).symm))
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, mul_apply_eq_comp] at hf
    have h := ih (fun x hx => hr x (Multiset.mem_cons_of_mem hx))
      (fun hx => hn (Multiset.mem_cons_of_mem hx)) _ hf
    rw [Multiset.card_cons]
    apply BReal.recover hne
    simpa only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, hi, zero_mul, sub_zero] using! h

/-- Parity sampling does not raise the total rank budget. -/
theorem Split.parity {d n : ℕ} {f : ℕ → ℝ} (hf : Split d f n) (a : ℕ) (b ρ : ℝ)
    (hρ : ρ ≠ 0) :
    ∃ ms : List Mode, rank ms ≤ n ∧
      ∀ k : ℕ, evaluate ms k = f (2*k+a) / (b * ρ ^ (2*k+a)) := by
  induction hf with
  | zero => exact ⟨[], le_rfl, by intro k; simp [evaluate]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨ms, hms, hm⟩ := ih₁
    obtain ⟨ns, hns, hn⟩ := ih₂
    exact ⟨ms ++ ns, by rw [rank_append]; exact Nat.add_le_add hms hns,
      by intro k; rw [evaluate_append, hm, hn, Pi.add_apply, add_div]⟩
  | term x c hx j _ =>
    let m : Mode := ⟨(x/ρ)^2, sq_pos_of_ne_zero (div_ne_zero hx hρ),
      C (c / b * (x/ρ)^a / (j.factorial : ℝ)) *
        (descPochhammer ℝ j).comp (C 2 * X + C (a : ℝ))⟩
    refine ⟨[m], ?_, fun k => ?_⟩
    · have ha : (C (2:ℝ) * X + C (a:ℝ)).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (by simp)
        · simp
      have hd : m.p.natDegree ≤ j := by
        refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
        apply (Nat.mul_le_mul_left _ ha).trans
        rw [Nat.mul_one, descPochhammer_natDegree]
      simpa [rank] using hd
    simp only [evaluate, Pi.add_apply, Pi.zero_apply, add_zero, Mode.eval, m, eval_mul, eval_C,
      eval_comp, eval_add, eval_X, atom, Nat.cast_choose_eq_descPochhammer_div ℝ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [← pow_mul, pow_add x, pow_add ρ, div_pow, div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem BReal.parity {d : ℕ} {f : ℕ → ℝ} (hf : BReal d f) (a : ℕ) (b ρ : ℝ)
    (hρ : ρ ≠ 0) :
    ∃ ms : List Mode, rank ms ≤ cap d ∧
      ∀ k : ℕ, evaluate ms k = f (2*k+a) / (b * ρ ^ (2*k+a)) := by
  obtain ⟨n,hn,h⟩ := hf
  obtain ⟨ms,hm,he⟩ := h.parity a b ρ hρ
  exact ⟨ms,hm.trans hn,he⟩

end Recurrence.Decomposition
