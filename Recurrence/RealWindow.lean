import Recurrence.LinearWindow

/-!
# Linear witness bounds away from mixed spectra

With all roots real, both parity signs stabilize after a linear-bit
transient. With no real root, a long nonnegative interval forces the
initial vector to vanish. In particular the linear bound holds for all
rational recurrences of order at most two.
-/

namespace Recurrence.Effective
open Complexity OrderFour RealModes Polynomial
open scoped ComplexConjugate

def realWindowConstant := 260 + linearWindowConstant

/-- Equal parity has a constant negative predicate after the transient,
without any assumption of ultimate positivity. -/
theorem allReal_sign (x : Input) (hd : x.E.order ≤ 4)
    (hr : ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z.im = 0)
    (a : ℕ) (ha : a ≤ 1) {j k : ℕ}
    (hj : Tail.transient (spectralConstant*(x.encode.length+1)) ≤ j)
    (hk : Tail.transient (spectralConstant*(x.encode.length+1)) ≤ k) :
    x.seq (2*j+a+x.E.order) < 0 ↔ x.seq (2*k+a+x.E.order) < 0 := by
  obtain ⟨t,ht,hn,hw,hf⟩ := real_shifted x hd hr
  obtain ⟨n,hcount,hsplit⟩ := algebraic_split x t _ ht hn hw hf
    (fun i hi => (ExprBound.seq _ (by omega)).mono (by decide))
  have ho : ExprBound x {0,0} 500 ((1:ℝ):ℂ) := by rw [Complex.ofReal_one]; exact .one
  obtain ⟨ms,hm,⟨r⟩⟩ := hsplit.parity hcount ha one_ne_zero ho ho
  have h₀ : ExprBound x ∅ (residueDepth 600) 0 := .zero
  have he : RealExpansion (evaluate ms) (spectralConstant*(x.encode.length+1)) := by
    rw [show spectralConstant*(x.encode.length+1) = sizeBudget (residueDepth 600) x by
      unfold sizeBudget heightBudget spectralConstant
      exact Nat.mul_assoc _ _ _]
    exact (r.classify ((modeBounds hd h₀ h₀).shrink (by decide))).1
  have h := he.same_sign hj hk
  simp only [hm, Complex.ratCast_re, one_pow, mul_one, div_one] at h
  exact_mod_cast h

private theorem window_size {A L : ℕ} :
    6 + 2 * Tail.transient (A*(L+1)) ≤ 2^((260+(9*A+20))*(L+1)) := by
  have he : 16+8*(A*(L+1)) + 3 ≤ (260+(9*A+20))*(L+1) := by ring_nf; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) he)
  unfold Tail.transient
  conv_rhs => rw [pow_add _ _ 3, show (2:ℕ)^3 = 8 by decide]
  have : 0 < 2^(16+8*(A*(L+1))) := by positivity
  omega

private theorem early_parity (x : Input) (hd : x.E.order ≤ 4) (t : ℕ)
    (hs : ∀ a ≤ 1, ∀ k ≥ t, x.seq (2*t+a+x.E.order) < 0 ↔ x.seq (2*k+a+x.E.order) < 0)
    (hn : ∃ n, x.seq n < 0) : ∃ i < 6+2*t, x.seq i < 0 := by
  obtain ⟨n,hn⟩ := hn
  by_cases h : n < 6 + 2*t
  · exact ⟨n,h,hn⟩
  let k := (n-x.E.order)/2
  let a := (n-x.E.order)%2
  have ha : a ≤ 1 := by unfold a; omega
  have hk : t ≤ k := by unfold k; omega
  have hnk : 2*k+a+x.E.order = n := by unfold k a; omega
  exact ⟨2*t+a+x.E.order,by omega,(hs a ha k hk).mpr (hnk.symm ▸ hn)⟩

theorem allReal_witness (x : Input) (hd : x.E.order ≤ 4)
    (hr : ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z.im = 0)
    (hn : ∃ n, x.seq n < 0) :
    ∃ i < 2^(realWindowConstant*(x.encode.length+1)), x.seq i < 0 := by
  obtain ⟨i,hi,hneg⟩ := early_parity x hd (Tail.transient (spectralConstant*(x.encode.length+1)))
    (fun a ha _ hk => allReal_sign x hd hr a ha le_rfl hk) hn
  unfold realWindowConstant linearWindowConstant
  exact ⟨i,hi.trans_le (window_size (A := spectralConstant) (L := x.encode.length)),hneg⟩

/-- No real root is needed for this branch, even if a single pair of
nonreal roots would have been admitted by the spectral test. -/
theorem noReal_witness (x : Input) (hd : x.E.order ≤ 4)
    (hr : ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z.im ≠ 0)
    (hn : ∃ n, x.seq n < 0) :
    ∃ i < 2^(260*(x.encode.length+1)), x.seq i < 0 := by
  let p := x.E.charPoly.map (algebraMap ℚ ℂ)
  let B := 256*(x.encode.length+1)
  have hcard : p.roots.card ≤ 4 :=
    (Polynomial.card_roots_map_le_natDegree x.E.charPoly).trans ((charPoly_degree_le x.E).trans hd)
  have hs : ∀ z ∈ p.roots, z.im ≠ 0 ∧ ∃ k : ℕ, k ≤ 2^B ∧ (z ^ k).re ≤ 0 :=
    fun z hz => ⟨hr z hz, Early.bounded_power (hr z hz)
      (nonreal_direction_gap x hd hz (hr z hz))⟩
  have hf := solution_annihilated x.E x.seq x.solves
  change aeval forward p (fun n => (x.seq n : ℂ)) = 0 at hf
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic x.E).map _)] at hf
  have hu : 4 + 8 * 2^B ≤ 2^(260*(x.encode.length+1)) := by
    have hp : 0 < 2^B := by positivity
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show B+4 ≤ 260*(x.encode.length+1) by unfold B; omega))
    rw [pow_add, show (2:ℕ)^4 = 16 by decide]
    omega
  by_contra! h
  have hz : x.E.IsSolution (0 : ℕ → ℚ) := by intro n; simp
  obtain ⟨n,hn⟩ := hn
  suffices he : x.seq = 0 by simp [he] at hn
  refine (x.E.eq_mk_of_is_sol_of_eq_init' (init := x.init) hz ?_).symm
  intro i
  have hi : i.val < 4 := i.isLt.trans_le hd
  have hlen : p.roots.card * (2 * 2^B) ≤ 8 * 2^B :=
    (Nat.mul_le_mul_right (2 * 2^B) hcard).trans_eq (by ring)
  have hw := Early.window_zero (2^B) i.val p.roots hs (fun n => (x.seq n : ℂ)) hf (by
    intro j _ hj
    simp only [Complex.ratCast_re]
    exact_mod_cast h j (by omega))
  rw [Complex.ratCast_re] at hw
  rw [← x.seq_init i, Pi.zero_apply]
  exact_mod_cast hw.symm

theorem linearWitness2 (x : Input) (hd : x.E.order ≤ 2) (hn : ∃ n, x.seq n < 0) :
    ∃ i < 2^(realWindowConstant*(x.encode.length+1)), x.seq i < 0 := by
  have hd' : x.E.order ≤ 4 := by omega
  by_cases h : ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z.im ≠ 0
  · obtain ⟨i,hi,hu⟩ := noReal_witness x hd' h hn
    exact ⟨i,hi.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))),hu⟩
  push Not at h
  obtain ⟨z,hz,hi⟩ := h
  have hr : (z.re : ℂ) ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)).symm ▸ hz
  have hs := rational_roots_shape x.E.charPoly ((charPoly_degree_le x.E).trans hd') hr
  rcases hs with hh | ⟨w,hw,t,ht,_⟩
  · exact allReal_witness x hd' hh hn
  have hcard : (x.E.charPoly.map (algebraMap ℚ ℂ)).roots.card ≤ 2 :=
    (Polynomial.card_roots_map_le_natDegree x.E.charPoly).trans
    ((charPoly_degree_le x.E).trans hd)
  rw [ht,Multiset.card_cons,Multiset.card_cons] at hcard
  have ht0 : t = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [ht,ht0] at hz
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
  rcases hz with rfl | rfl
  · exact (hw hi).elim
  · rw [Complex.conj_im, neg_eq_zero] at hi
    exact (hw hi).elim

end Recurrence.Effective
