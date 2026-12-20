import Recurrence.Decomposition
import Recurrence.ExpressionHeight

/-!
# The coefficient of a simple characteristic root

After shifting by the input order, applying the other linear factors at
index zero uses only the first eight values of the original sequence. Each
factor adds two levels of arithmetic. The resulting value divided by the
product of root differences is the coefficient in the shifted sequence.
-/

namespace Recurrence.Effective
open Polynomial Complexity OrderFour Decomposition
open scoped ComplexConjugate

private theorem product_expr (x : Input) {f : ℕ → ℂ} {d : ℕ} {z : ℂ}
    (hz : ExprBound x ∅ 0 z) (s : Multiset ℂ)
    (hr : ∀ r ∈ s, ExprBound x ∅ 0 r) (n : ℕ)
    (hf : ∀ i ≤ n + s.card, ExprBound x ∅ d (f i)) :
    ExprBound x ∅ (d + 2*s.card) (aeval forward (s.map fun r => X - C r).prod f n) ∧
    ExprBound x ∅ (d + 2*s.card) ((s.map fun r => X - C r).prod.eval z) := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.card_zero, mul_zero, add_zero, Multiset.map_zero, Multiset.prod_zero,
      map_one, one_apply_eq_self, eval_one] at *
    exact ⟨hf n le_rfl, .one⟩
  | cons w s ih =>
    have hw := hr w (Multiset.mem_cons_self ..)
    have hs (r) (h : r ∈ s) := hr r (Multiset.mem_cons_of_mem h)
    rw [Multiset.card_cons] at hf
    obtain ⟨hv,he⟩ := ih hs n (fun i hi => hf i (by omega))
    have hu := (ih hs (n+1) (fun i hi => hf i (by omega))).1
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons,
      show d + 2*(s.card+1) = d + 2*s.card + 1 + 1 by omega,
      map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Pi.sub_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
      eval_mul, eval_sub, eval_X, eval_C]
    exact ⟨(hu.mono (Nat.le_succ _)).sub ((hw.mono (Nat.zero_le _)).mul hv),
      ((hz.sub hw).mono (by omega)).mul (he.mono (Nat.le_succ _))⟩

private theorem product_geometric (s : Multiset ℂ) (z c : ℂ) (n : ℕ) :
    aeval forward (s.map fun r => X - C r).prod (fun i => c * z^i) n =
      (s.map fun r => X - C r).prod.eval z * (c * z^n) := by
  induction s using Multiset.induction_on generalizing n with
  | empty => simp
  | cons w s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_apply_eq_comp, map_sub, aeval_X,
      aeval_C, LinearMap.sub_apply, Pi.sub_apply, Module.algebraMap_end_apply,
      Pi.smul_apply, smul_eq_mul, eval_mul, eval_sub, eval_X, eval_C]
    change aeval forward _ _ (n+1) - _ = _
    rw [ih, ih, pow_succ]
    ring

/-- The residual and the amplitude can both be expressed at bounded depth.
The degree of the complementary factor counts the number of shifts used. -/
theorem project_expr (x : Input) {f : ℕ → ℂ} {d : ℕ} {z : ℂ} {s : Multiset ℂ}
    (hz : z ∉ s) (hroot : ExprBound x ∅ 0 z)
    (hr : ∀ r ∈ s, ExprBound x ∅ 0 r)
    (hf : aeval forward ((X - C z) * (s.map fun r => X - C r).prod) f = 0)
    (hvals : ∀ i ≤ s.card, ExprBound x ∅ d (f i)) :
    ∃ (c : ℂ) (g : ℕ → ℂ), ExprBound x ∅ (d+2*s.card+1) c ∧
      aeval forward (s.map fun r => X - C r).prod g = 0 ∧
      (∀ n, f n = g n + c * z^n) ∧
      (∀ n ≤ s.card, ExprBound x ∅ (d+2*s.card+3) (g n)) := by
  let p := (s.map fun r => X - C r).prod
  have hp : p.eval z ≠ 0 := product_eval_ne hz
  obtain ⟨c,g,hg,he⟩ := project p z hp f hf
  have hc : c = aeval forward p f 0 / p.eval z := by
    have h : f = g + (fun n => c * z^n) := funext he
    rw [h, map_add, hg, zero_add]
    unfold p
    rw [product_geometric, pow_zero, mul_one, mul_div_cancel_left₀ _ hp]
  obtain ⟨hu,hv⟩ := product_expr x hroot s hr 0 (by simpa using hvals)
  have hbound : ExprBound x ∅ (d+2*s.card+1) c := hc.symm ▸ hu.div hv
  refine ⟨c,g,hbound,hg,he,fun n hn => ?_⟩
  rw [show g n = f n - c*z^n by rw [he, add_sub_cancel_right]]
  exact ((hvals n hn).mono (by omega)).sub (hbound.mul ((hroot.pow n).mono (by omega)))

private theorem shifted_product (x : Input) :
    aeval forward ((x.E.charPoly.map (algebraMap ℚ ℂ)).roots.map fun r => X - C r).prod
      (fun n => (x.seq (n+x.E.order) : ℂ)) = 0 := by
  let p := x.E.charPoly.map (algebraMap ℚ ℂ)
  let f := fun n => (x.seq n : ℂ)
  have he : aeval forward p f = 0 := solution_annihilated x.E x.seq x.solves
  have hs : (fun n => (x.seq (n+x.E.order) : ℂ)) =
      aeval forward (X^x.E.order : ℂ[X]) f := by
    rw [map_pow, aeval_X]
    exact funext fun n => (forward_pow f n _).symm
  rw [← (IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic x.E).map _),
    hs, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, he, map_zero]

/-- For any simple root, the amplitude after the fixed shift has depth at
most seven in the input entries and roots. -/
theorem project_shifted_simple (x : Input) (hd : x.E.order ≤ 4) {z : ℂ} {s : Multiset ℂ}
    (hs : (x.E.charPoly.map (algebraMap ℚ ℂ)).roots = z ::ₘ s) (hz : z ∉ s) :
    ∃ (c : ℂ) (g : ℕ → ℂ), ExprBound x ∅ 7 c ∧
      aeval forward (s.map fun r => X - C r).prod g = 0 ∧
      (∀ n, (x.seq (n+x.E.order) : ℂ) = g n + c*z^n) ∧
      (∀ n ≤ 3, ExprBound x ∅ 9 (g n)) := by
  have hsize : (x.E.charPoly.map (algebraMap ℚ ℂ)).roots.card ≤ 4 :=
    (Polynomial.card_roots_map_le_natDegree x.E.charPoly).trans
    ((charPoly_degree_le x.E).trans hd)
  rw [hs, Multiset.card_cons] at hsize
  have hr (r) (h : r ∈ z ::ₘ s) : ExprBound x ∅ 0 r := .root (hs.symm ▸ h)
  have hf := shifted_product x
  rw [hs, Multiset.map_cons, Multiset.prod_cons] at hf
  have hroot := hr z (Multiset.mem_cons_self ..)
  obtain ⟨c,g,hc,hg,he,_⟩ := project_expr x (d := 0) hz hroot
    (fun r h => hr r (Multiset.mem_cons_of_mem h)) hf
    (fun n hn => .seq _ (by omega))
  have hc' := hc.mono (show 0+2*s.card+1 ≤ 7 by omega)
  refine ⟨c,g,hc',hg,he,fun n hn => ?_⟩
  rw [show g n = (x.seq (n+x.E.order) : ℂ) - c*z^n by rw [he, add_sub_cancel_right]]
  have hval : ExprBound x ∅ 0 (x.seq (n+x.E.order)) := .seq _ (by omega)
  exact (hval.mono (by decide)).sub (hc'.mul ((hroot.pow n).mono (by omega)))

/-- Remove only the zero factors in the chosen subproduct. Keeping a fixed
factor p separate lets us retain the conjugate pair during the shift. -/
private theorem strip_product (p : ℂ[X]) (s : Multiset ℂ) (f : ℕ → ℂ)
    (hf : aeval forward (p * (s.map fun w => X - C w).prod) f = 0)
    (d : ℕ) (hd : s.card ≤ d) :
    ∃ t : Multiset ℂ, t.card ≤ s.card ∧ 0 ∉ t ∧ (∀ w ∈ t, w ∈ s) ∧
      aeval forward (p * (t.map fun w => X - C w).prod) (fun n => f (n+d)) = 0 := by
  by_cases hz : 0 ∈ s
  · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.card_cons] at hd
    rw [Multiset.map_cons, Multiset.prod_cons, map_zero, sub_zero, mul_comm X, ← mul_assoc,
      map_mul, mul_apply_eq_comp, aeval_X] at hf
    obtain ⟨t, hcard, ht, hall, h⟩ := strip_product p u (fun n => f (n+1)) hf (d-1) (by omega)
    refine ⟨t, hcard.trans (by rw [Multiset.card_cons]; omega), ht,
      fun w hw => Multiset.mem_cons_of_mem (hall w hw), ?_⟩
    simpa only [Nat.add_assoc, Nat.sub_add_cancel (show 1 ≤ d by omega)] using h
  refine ⟨s, le_rfl, hz, fun _ h => h, ?_⟩
  have hs : (fun n => f (n+d)) = aeval forward (X^d : ℂ[X]) f := by
    rw [map_pow, aeval_X]
    exact funext fun n => (forward_pow f n _).symm
  rw [hs, ← mul_apply_eq_comp, ← map_mul, mul_comm _ (X^d), map_mul, mul_apply_eq_comp,
    hf, map_zero]
termination_by s.card
decreasing_by
  simp_all only [Multiset.card_cons]
  omega

/-- On the real branch the shifted annihilator has only nonzero real
roots. Multiplicities of nonzero roots are retained. -/
theorem real_shifted (x : Input) (hd : x.E.order ≤ 4)
    (hr : ∀ w ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, w.im = 0) :
    ∃ t : Multiset ℂ, t.card ≤ 4 ∧ 0 ∉ t ∧ (∀ w ∈ t, w.im = 0 ∧ ExprBound x ∅ 0 w) ∧
      aeval forward (t.map fun w => X - C w).prod (fun n => (x.seq (n+x.E.order) : ℂ)) = 0 := by
  let p := x.E.charPoly.map (algebraMap ℚ ℂ)
  have hsize : p.roots.card ≤ x.E.order :=
    (Polynomial.card_roots_map_le_natDegree x.E.charPoly).trans (charPoly_degree_le x.E)
  have hf : aeval forward p (fun n => (x.seq n : ℂ)) = 0 := solution_annihilated x.E x.seq x.solves
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic x.E).map _)] at hf
  obtain ⟨t, hcard, ht, hall, h⟩ := strip_product 1 p.roots (fun n => (x.seq n : ℂ))
    (by rw [one_mul]; exact hf) _ hsize
  rw [one_mul] at h
  exact ⟨t,hcard.trans (hsize.trans hd),ht,fun w hw => ⟨hr w (hall w hw), .root (hall w hw)⟩,h⟩

/-- The residual from two successive projections has at most two real
factors. The initial residual values and the combined oscillatory amplitude
are expressions of depth at most sixteen. -/
theorem project_shifted_pair_supported (x : Input) (hd : x.E.order ≤ 4) {z : ℂ} {s : Multiset ℂ}
    (hs : (x.E.charPoly.map (algebraMap ℚ ℂ)).roots = z ::ₘ conj z ::ₘ s)
    (hi : z.im ≠ 0) (hr : ∀ w ∈ s, w.im = 0) :
    ∃ (t : Multiset ℂ) (c : ℂ) (g : ℕ → ℂ), t.card ≤ 2 ∧ 0 ∉ t ∧ (∀ w ∈ t, w ∈ s) ∧
      (∀ w ∈ t, w.im = 0 ∧ ExprBound x ∅ 0 w) ∧ ExprBound x ∅ 16 c ∧
      aeval forward (t.map fun r => X - C r).prod g = 0 ∧
      (∀ n, (x.seq (n+x.E.order) : ℝ) = (g n).re + pair c z n) ∧
      (∀ n ≤ 3, ExprBound x ∅ 16 (g n)) := by
  let p := x.E.charPoly.map (algebraMap ℚ ℂ)
  have hsize : p.roots.card ≤ x.E.order :=
    (Polynomial.card_roots_map_le_natDegree x.E.charPoly).trans (charPoly_degree_le x.E)
  change p.roots = _ at hs
  rw [hs, Multiset.card_cons, Multiset.card_cons] at hsize
  have hf : aeval forward p (fun n => (x.seq n : ℂ)) = 0 := solution_annihilated x.E x.seq x.solves
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic x.E).map _), hs,
    Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ← mul_assoc] at hf
  obtain ⟨t, hcard, ht, hall, h⟩ := strip_product ((X-C z)*(X-C (conj z))) s
    (fun n => (x.seq n : ℂ)) hf x.E.order (by omega)
  have h' : aeval forward ((X-C z) * ((conj z ::ₘ t).map fun w => X - C w).prod)
      (fun n => (x.seq (n+x.E.order) : ℂ)) = 0 := by
    rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]
    exact h
  have hz : ExprBound x ∅ 0 z := .root (by change z ∈ p.roots; rw [hs]; exact Multiset.mem_cons_self ..)
  have hw (w) (hw : w ∈ t) : ExprBound x ∅ 0 w := by
    apply ExprBound.root
    change w ∈ p.roots
    rw [hs]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (hall w hw))
  have hzc : z ∉ conj z ::ₘ t := by
    intro he
    rcases Multiset.mem_cons.mp he with he | he
    · exact hi (Complex.conj_eq_iff_im.mp he.symm)
    · exact hi (hr _ (hall _ he))
  have hcz : conj z ∉ t := by
    intro he
    have him := hr _ (hall _ he)
    exact hi (by simpa using him)
  have hcroot (w) (hmem : w ∈ conj z ::ₘ t) : ExprBound x ∅ 0 w := by
    rcases Multiset.mem_cons.mp hmem with rfl | hm
    · exact hz.conjugate
    · exact hw w hm
  have htw : (conj z ::ₘ t).card ≤ 3 := by rw [Multiset.card_cons]; omega
  obtain ⟨a,v,ha,hv,he,_⟩ := project_expr x (d := 0) hzc hz hcroot h'
    (fun n hn => .seq _ (by omega))
  rw [Multiset.map_cons, Multiset.prod_cons] at hv
  have ha' : ExprBound x ∅ 7 a := ha.mono (by omega)
  have hv' (n) (hn : n ≤ 3) : ExprBound x ∅ 9 (v n) := by
    rw [show v n = (x.seq (n+x.E.order) : ℂ) - a*z^n by rw [he, add_sub_cancel_right]]
    have hval : ExprBound x ∅ 0 (x.seq (n+x.E.order)) := .seq _ (by omega)
    exact (hval.mono (by decide)).sub (ha'.mul ((hz.pow n).mono (by omega)))
  obtain ⟨b,g,hb,hg,he',_⟩ := project_expr x (d := 9) hcz hz.conjugate hw hv
    (fun n hn => hv' n (by omega))
  have hb' : ExprBound x ∅ 14 b := hb.mono (by omega)
  refine ⟨t,(a + conj b)/2,g,by omega,ht,hall,fun w hw' => ⟨hr _ (hall _ hw'), hw w hw'⟩,
    ((ha'.mono (by decide)).add hb'.conjugate).div .two, hg,fun n => ?_,fun n hn => ?_⟩
  · rw [← Complex.ratCast_re, he, he', Complex.add_re, Complex.add_re, combine_pair]
    ring
  · rw [show g n = v n - b * conj z^n by rw [he', add_sub_cancel_right]]
    exact ((hv' n hn).mono (by decide)).sub (hb'.mul ((hz.conjugate.pow n).mono (by omega)))

theorem project_shifted_pair (x : Input) (hd : x.E.order ≤ 4) {z : ℂ} {s : Multiset ℂ}
    (hs : (x.E.charPoly.map (algebraMap ℚ ℂ)).roots = z ::ₘ conj z ::ₘ s)
    (hi : z.im ≠ 0) (hr : ∀ w ∈ s, w.im = 0) :
    ∃ (t : Multiset ℂ) (c : ℂ) (g : ℕ → ℂ), t.card ≤ 2 ∧ 0 ∉ t ∧
      (∀ w ∈ t, w.im = 0 ∧ ExprBound x ∅ 0 w) ∧ ExprBound x ∅ 16 c ∧
      aeval forward (t.map fun r => X - C r).prod g = 0 ∧
      (∀ n, (x.seq (n+x.E.order) : ℝ) = (g n).re + pair c z n) ∧
      (∀ n ≤ 3, ExprBound x ∅ 16 (g n)) := by
  obtain ⟨t,c,g,ht,hn,_,hw,hc,hf,he,hg⟩ := project_shifted_pair_supported x hd hs hi hr
  exact ⟨t,c,g,ht,hn,hw,hc,hf,he,hg⟩

end Recurrence.Effective
