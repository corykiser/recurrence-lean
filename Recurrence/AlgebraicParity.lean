import Recurrence.AlgebraicSplit
import Recurrence.RawModes

/-!
# Parity normalization with bounded coefficients

A binomial atom of index below four becomes a degree-at-most-three
polynomial times a positive exponential after restricting to a parity.
The descending factorial recurrence controls every coefficient under
the affine change of variable. The resulting list and its raw expansion
use the same ungrouped terms.
-/

noncomputable section
namespace Recurrence.Effective
open Complexity Polynomial RealModes Decomposition

variable {x : Input} {S : Set ℂ} {D n a : ℕ} {f : ℕ → ℝ} {b ρ : ℝ}

private def modeAt (ms : List Mode) (i : ℕ) : Mode :=
  ms[i]?.getD ⟨1, zero_lt_one, 0⟩

private theorem modeAt_mem (ms : List Mode) (i : ℕ) (hi : i ∈ Finset.range ms.length) :
    modeAt ms i ∈ ms := by
  have h := Finset.mem_range.mp hi
  simp only [modeAt, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem _

private theorem evaluate_modes (ms : List Mode) (k : ℕ) :
    evaluate ms k = ∑ i ∈ Finset.range ms.length, (modeAt ms i).eval k := by
  induction ms with
  | nil => simp [evaluate]
  | cons m ms ih =>
    rw [List.length_cons, Finset.sum_range_succ', evaluate, Pi.add_apply, ih, add_comm]
    simp [modeAt]

/-- Convert a list of bounded polynomial modes to the dense coefficient
format, using the positions in the list as the term indices. -/
theorem rawModes_of_list (ms : List Mode) (hm : ms.length ≤ D)
    (hs : ∀ m ∈ ms, m.p.natDegree ≤ D ∧ ExprBound x S D (m.base : ℂ) ∧
      ∀ i, ExprBound x S D (m.p.coeff i : ℂ)) :
    Nonempty (RawModes x S D (evaluate ms)) := by
  refine ⟨⟨Finset.range ms.length, by simpa, fun i => (modeAt ms i).base,
    fun i _ => (modeAt ms i).pos, fun i hi => (hs _ (modeAt_mem ms i hi)).2.1,
    fun i j => (modeAt ms i).p.coeff j, fun i hi j _ => (hs _ (modeAt_mem ms i hi)).2.2 j,
    ?_⟩⟩
  intro k
  rw [evaluate_modes]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd := (hs _ (modeAt_mem ms i hi)).1
  rw [Mode.eval, eval_eq_sum_range' (Nat.lt_succ_of_le hd), mul_comm]

private theorem parity_pochhammer (ha : a ≤ 1) (j : ℕ) (hj : j < 4) (k : ℕ) :
    ExprBound x S (3*j)
      (((descPochhammer ℝ j).comp (C 2 * X + C (a : ℝ))).coeff k : ℂ) := by
  induction j generalizing k with
  | zero =>
    rw [descPochhammer_zero, one_comp, coeff_one]
    split
    · rw [Complex.ofReal_one]; exact .one
    · rw [Complex.ofReal_zero]; exact .zero
  | succ j ih =>
    let p := (descPochhammer ℝ j).comp (C 2 * X + C (a : ℝ))
    have hp (k : ℕ) : ExprBound x S (3*j) (p.coeff k : ℂ) := ih (by omega) k
    have hX : ExprBound x S (3*j+1) (((p * C 2) * X).coeff k : ℂ) := by
      cases k with
      | zero => rw [coeff_mul_X_zero, Complex.ofReal_zero]; exact .zero
      | succ k =>
        rw [coeff_mul_X, coeff_mul_C, Complex.ofReal_mul, Complex.ofReal_ofNat]
        exact (hp k).mul .two
    have hC (r : ℕ) (hr : r ≤ 8) :
        ExprBound x S (3*j+1) ((p * C (r : ℝ)).coeff k : ℂ) := by
      rw [coeff_mul_C, Complex.ofReal_mul, Complex.ofReal_natCast]
      exact (hp k).mul ((ExprBound.smallNat r hr).mono (Nat.zero_le _))
    rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp,
      ← C_eq_natCast, C_comp, mul_sub, mul_add p, ← mul_assoc, coeff_sub, coeff_add,
      Complex.ofReal_sub, Complex.ofReal_add, show 3*(j+1) = 3*j+1+1+1 by omega]
    exact (hX.add (hC a (by omega))).sub ((hC j (by omega)).mono (Nat.le_succ _))

private theorem atom_coeff_bound {t c : ℝ}
    (ht : ExprBound x S D (t : ℂ)) (hc : ExprBound x S D (c : ℂ))
    (hb : ExprBound x S D (b : ℂ)) (hr : ExprBound x S D (ρ : ℂ))
    (ha : a ≤ 1) (j : ℕ) (hj : j < 4) (k : ℕ) :
    ExprBound x S (D+100)
      (((C (c / b * (t/ρ)^a / (j.factorial : ℝ)) *
        (descPochhammer ℝ j).comp (C 2 * X + C (a : ℝ))).coeff k) : ℂ) := by
  have hfac : j.factorial ≤ 8 := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  rw [coeff_C_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have h := ((hc.div hb).mul ((ht.div hr).parity_pow ha)).div
    ((ExprBound.smallNat j.factorial hfac).mono (Nat.zero_le _))
  exact (h.mono (show D+1+1+1 ≤ D+99 by omega)).mul
    ((parity_pochhammer ha j hj k).mono (by omega))

private theorem ASplit.parity_list (h : ASplit x D 4 f n) (ha : a ≤ 1) (hρ : ρ ≠ 0)
    (hb : ExprBound x S D (b : ℂ)) (hr : ExprBound x S D (ρ : ℂ)) :
    ∃ ms : List Mode, ms.length ≤ n ∧
      (∀ m ∈ ms, m.p.natDegree ≤ D+100 ∧ ExprBound x S (D+100) (m.base : ℂ) ∧
        ∀ i, ExprBound x S (D+100) (m.p.coeff i : ℂ)) ∧
      ∀ k, evaluate ms k = f (2*k+a) / (b * ρ^(2*k+a)) := by
  induction h with
  | zero => exact ⟨[], le_rfl, by simp, by intro k; simp [evaluate]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨ms, hms, hs, hm⟩ := ih₁
    obtain ⟨ns, hns, ht, hn⟩ := ih₂
    refine ⟨ms ++ ns, by rw [List.length_append]; exact Nat.add_le_add hms hns, ?_, ?_⟩
    · intro m hmem
      exact (List.mem_append.mp hmem).elim (hs m) (ht m)
    · intro k
      rw [evaluate_append, hm, hn, Pi.add_apply, add_div]
  | term t c ht j hj ht' hc' =>
    let m : Mode := ⟨(t/ρ)^2, sq_pos_of_ne_zero (div_ne_zero ht hρ),
      C (c / b * (t/ρ)^a / (j.factorial : ℝ)) *
        (descPochhammer ℝ j).comp (C 2 * X + C (a : ℝ))⟩
    have htS : ExprBound x S D (t : ℂ) := ht'.enlarge (Set.empty_subset _)
    have hcS : ExprBound x S D (c : ℂ) := hc'.enlarge (Set.empty_subset _)
    refine ⟨[m], by simp, ?_, fun k => ?_⟩
    · intro u hu
      obtain rfl := List.mem_singleton.mp hu
      refine ⟨?_, ?_, atom_coeff_bound htS hcS hb hr ha j hj⟩
      · have hdeg : (C (2 : ℝ) * X + C (a : ℝ)).natDegree ≤ 1 := by
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (natDegree_C_mul_le _ _).trans (by simp)
          · simp
        refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
        apply (Nat.mul_le_mul_left _ hdeg).trans
        rw [Nat.mul_one, descPochhammer_natDegree]
        omega
      · change ExprBound _ _ _ (((t/ρ)^2 : ℝ) : ℂ)
        rw [Complex.ofReal_pow, Complex.ofReal_div]
        exact (htS.div hr).sq.mono (by omega)
    simp only [evaluate, Pi.add_apply, Pi.zero_apply, add_zero, Mode.eval, m, eval_mul, eval_C,
      eval_comp, eval_add, eval_X, atom, Nat.cast_choose_eq_descPochhammer_div ℝ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [← pow_mul, pow_add t, pow_add ρ, div_pow, div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Both parities preserve the field-expression bounds. The shift and
the normalization parameters do not have to come from a unit phase. -/
theorem ASplit.parity (h : ASplit x D 4 f n) (hn : n ≤ 41) (ha : a ≤ 1)
    (hρ : ρ ≠ 0) (hb : ExprBound x S D (b : ℂ)) (hr : ExprBound x S D (ρ : ℂ)) :
    ∃ ms : List Mode, (∀ k, evaluate ms k = f (2*k+a) / (b * ρ^(2*k+a))) ∧
      Nonempty (RawModes x S (D+100) (evaluate ms)) := by
  obtain ⟨ms, hm, hs, he⟩ := h.parity_list ha hρ hb hr
  exact ⟨ms, he, rawModes_of_list ms (hm.trans (by omega)) hs⟩

end Recurrence.Effective
