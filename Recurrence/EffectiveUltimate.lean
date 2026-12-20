import Recurrence.EffectiveBound

/-!
# Ultimate positivity without a quantitative return rate below one

An irrational rotation visits any fixed open arc at arbitrarily large times.
For eventual positivity it suffices that the finitely many chords used in
the return argument are nonzero. Their sizes do not enter the bit budget.
Only the critical approach from below to limit one still requires an
inhomogeneous separation estimate in this argument.
-/

noncomputable section
namespace Recurrence.Effective

open FromRecurrence RealModes Complexity

/-- A qualitative nonreturn property. -/
def Nonperiodic (α : ℝ) : Prop := ∀ q : ℕ, 0 < q → 0 < Tail.chord (q * α)

theorem nonperiodic_of_unit {z : ℂ} (hz : ‖z‖ = 1) (h : ∀ q : ℕ, 0 < q → z^q ≠ 1) :
    Nonperiodic (-Tail.turns z) := by
  intro q hq
  have hc : 0 < ‖(1:ℂ) * z^q - 1‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (by simpa using h q hq))
  rw [← phase_chord norm_one hz] at hc
  simpa [Tail.turns, Tail.chord] using hc

/-- The finite set of nonzero chord lengths has a positive minimum.
The resulting integer may be arbitrarily large. -/
theorem finite_separation {α : ℝ} {J : ℕ}
    (h : ∀ q : ℕ, 0 < q → q ≤ J → 0 < Tail.chord (q * α)) :
    ∃ B : ℕ, ∀ q : ℕ, 0 < q → q ≤ J → 1 ≤ (B:ℝ) * Tail.chord (q * α) := by
  induction J with
  | zero => exact ⟨0, fun q hq h' => by omega⟩
  | succ j ih =>
    obtain ⟨B,hB⟩ := ih (fun q hq hq' => h q hq (Nat.le_succ_of_le hq'))
    obtain ⟨C,hC⟩ := exists_nat_ge (1 / Tail.chord (((j+1 : ℕ):ℝ) * α))
    refine ⟨B+C, fun q hq hq' => ?_⟩
    rw [Nat.cast_add]
    rcases eq_or_lt_of_le hq' with e|e
    · subst q
      have hp := h _ hq le_rfl
      exact ((div_le_iff₀ hp).mp hC).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hp.le)
    · exact (hB q hq (Nat.le_of_lt_succ e)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (h q hq hq').le)

/-- A baseline separated below one forces a violation beyond every threshold.
No bound on B is part of the conclusion or a hypothesis. -/
theorem arbitrarily_late {M : ℕ} {α β ℓ : ℝ} {A : ℕ → ℝ}
    (ha : ∀ n, Tail.transient M ≤ n → |A n - ℓ| ≤ Tail.envelope M n)
    (hl : ℓ ≤ 1 - margin M)
    (hr : ∀ q : ℕ, 0 < q → q ≤ Tail.netSize M → 0 < Tail.chord (q * α))
    (N : ℕ) : ∃ n ≥ N, Tail.value A α β n < 0 := by
  have hj : 0 < Tail.netSize M := by unfold Tail.netSize; positivity
  have hnet : 32 / (Tail.netSize M:ℝ)^2 ≤ margin M / 2 := by
    unfold Tail.netSize margin
    push_cast
    rw [← div_mul_eq_div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_mul, show (32:ℝ) = 2^5 by norm_num, ← pow_succ, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨B,hB⟩ := finite_separation hr
  have hh : ∀ n, max N (Tail.transient M) ≤ n →
      A n ≤ 1 - 32 / (Tail.netSize M:ℝ)^2 := by
    intro n hn
    have hn' := (le_max_right _ _).trans hn
    have he := (abs_le.mp (ha n hn')).2
    linarith [envelope_margin hn', margin_pos M]
  obtain ⟨n,hn,_,h⟩ := Tail.subcritical_failure (β := β) hj hB hh
  exact ⟨n, (le_max_left _ _).trans hn, h⟩

/-- No bit-size bound on the return time, the margin or even the spectral
size parameter is needed for this negative branch. -/
def Low (m : Model) : Prop :=
  m.b = 1 ∧ Nonperiodic m.α ∧ ∃ M ℓ, Nonempty (Baseline (evaluate m.a) ℓ M) ∧
    ℓ ≤ 1 - margin M

theorem Low.failure {m : Model} (h : Low m) (N : ℕ) : ∃ n ≥ N, m.eval n < 0 := by
  obtain ⟨hb, hr, M, ℓ, ⟨p⟩, hl⟩ := h
  have ha := Tail.approaches_of_modes p.terms p.coeff p.ratio p.count p.size p.separated
    p.expansion
  obtain ⟨n, hn, hneg⟩ := arbitrarily_late (β := m.β) (α := m.α) ha hl
    (fun q hq _ => hr q hq) N
  refine ⟨n,hn,?_⟩
  rw [Model.eval, hb, one_mul]
  exact hneg

/-- On an ultimately nonnegative signal, an analytic certificate implies
nonnegativity immediately after the transient. A quantitative return time
for the subcritical case is unnecessary. -/
theorem stable_of_analytic {m : Model} {M : ℕ} (hb : m.b = 1)
    (ht : Tail.TailData (evaluate m.a) m.α m.β M) (N : ℕ)
    (hN : ∀ i ≥ N, ¬m.eval i < 0) : ∀ i ≥ Tail.transient M, ¬m.eval i < 0 := by
  have he (k : ℕ) : m.eval k = Tail.value (evaluate m.a) m.α m.β k := by
    rw [Model.eval, hb, one_mul]
    rfl
  intro i hi' hneg
  rw [he] at hneg
  rcases ht with h | h | ⟨ℓ,h⟩
  · exact (sub_nonneg.mpr ((Real.cos_le_one _).trans (h _ hi'))).not_gt hneg
  · let k := max N (Tail.transient M)
    apply hN k (le_max_left ..)
    rw [he]
    exact sub_neg.mpr ((h k (le_max_right ..)).trans_le (Real.neg_one_le_cos _))
  · rcases lt_or_ge ℓ 1 with hl|hl
    · have hs := h.separated hl.ne
      rw [abs_of_neg (sub_neg.mpr hl)] at hs
      have low : ℓ ≤ 1 - margin M := by unfold margin; linarith
      have hr (q : ℕ) (hq : 0 < q) (hJ : q ≤ Tail.netSize M) :
          0 < Tail.chord (q * m.α) :=
        (by unfold Tail.gap; positivity : 0 < Tail.gap M q).trans_le (h.belowOne hl q hq hJ)
      obtain ⟨k,hk,hneg'⟩ := arbitrarily_late (β := m.β) h.approaches low hr N
      exact hN k hk ((he k).symm ▸ hneg')
    · exact (Tail.high_limit_positive h hl hi').not_gt hneg

/-- For bounds on yes instances of ultimate positivity the supplied horizon
is also a stabilization threshold. -/
theorem stable_of_certified {m : Model} {K : ℕ} (h : Certified m K) (N : ℕ)
    (hN : ∀ i ≥ N, ¬m.eval i < 0) : ∀ i ≥ K, ¬m.eval i < 0 := by
  cases h with
  | repeating j p hp hs =>
    intro i hi hneg
    have hrep (t : ℕ) : m.eval (i+t*p) < 0 := by
      induction t with
      | zero => simpa using hneg
      | succ t ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact (hs _ (by omega)).mpr ih
    have hnp := Nat.le_mul_of_pos_right N hp
    exact hN (i+N*p) (by omega) (hrep N)
  | analytic M hb ht =>
    exact fun i hi => stable_of_analytic hb ht N hN i ((Tail.transient_lt_horizon M).le.trans hi)

/-- Each translated and scaled sequence solves the original recurrence. -/
private theorem translated (x : Input) (j : ℕ) (c : ℚ) :
    x.E.IsSolution (fun n => c * x.seq (n+j)) := by
  intro n
  dsimp only
  rw [Nat.add_right_comm n x.E.order j, x.solves (n+j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_right_comm n (i:ℕ) j, mul_left_comm]

private theorem real_root_of_positive_shift {x : Input} (hd : x.E.order ≤ 4)
    {u : ℕ → ℚ} (hu : x.E.IsSolution u) (hn : u ≠ 0) (hp : ∀ n, 0 ≤ u n) :
    Admissible x := by
  rcases OrderFour.orderFour_reduction x.E u hd hu hn with h|⟨n,h⟩
  · exact .inl h
  · exact ((hp n).not_gt h).elim

/-- A finite nonzero signal still has a real root. Shift to its last nonzero
entry and multiply by that entry to obtain a nonnegative solution. -/
private theorem finite_signal {x : Input} (hd : x.E.order ≤ 4) (N : ℕ)
    (hz : ∀ n, x.seq (n+N) = 0) : Admissible x := by
  induction N with
  | zero => exact .inr (funext hz)
  | succ N ih =>
    by_cases h : x.seq N = 0
    · apply ih
      intro n
      cases n with
      | zero => simpa using h
      | succ n => rw [Nat.succ_add]; exact hz n
    · apply real_root_of_positive_shift hd (translated x N (x.seq N))
      · intro he
        have h0 := congrFun he 0
        simp [h] at h0
      · intro n
        cases n with
        | zero => rw [Nat.zero_add]; exact mul_self_nonneg _
        | succ n =>
          rw [show n+1+N = n+(N+1) by omega, hz]
          simp

theorem admissible_of_ultimate {x : Input} (hd : x.E.order ≤ 4) (N : ℕ)
    (hp : ∀ i ≥ N, 0 ≤ x.seq i) : Admissible x := by
  by_cases he : (fun n => (1:ℚ) * x.seq (n+N)) = 0
  · exact finite_signal hd N (fun n => by simpa using congrFun he n)
  · exact real_root_of_positive_shift hd (translated x N 1) he
      (fun n => by rw [one_mul]; exact hp _ (by omega))

/-- Low, nontorsion limits may use the unbounded qualitative branch instead
of a polynomial-size homogeneous logarithm estimate. -/
def WeakData (m : Model) (M : ℕ) : Prop := SpectralData m M ∨ Low m

theorem WeakData.stable {m : Model} {M : ℕ} (h : WeakData m M) (N : ℕ)
    (hN : ∀ i ≥ N, ¬m.eval i < 0) : ∀ i ≥ parityBound M, ¬m.eval i < 0 := by
  rcases h with h|h
  · obtain ⟨K,hK,hc⟩ := h.certified
    exact fun i hi => stable_of_certified hc N hN i (hK.trans hi)
  · obtain ⟨n,hn,hneg⟩ := h.failure N
    exact (hN n hn hneg).elim

def SmallWeakSpectra4 : Prop :=
  ∃ k : ℕ, ∀ x : Input, x.E.order ≤ 4 → Admissible x → x.seq ≠ 0 →
    ∃ (M : ℕ) (e o : Model), M ≤ (x.encode.length+2)^k ∧
      Represents x.seq x.E.order e o ∧ WeakData e M ∧ WeakData o M

theorem SmallSpectra4.weak (h : SmallSpectra4) : SmallWeakSpectra4 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k, fun x hd ha hn => ?_⟩
  obtain ⟨M,e,o,hm,hr,he,ho⟩ := hk x hd ha hn
  exact ⟨M,e,o,hm,hr,Or.inl he,Or.inl ho⟩

theorem SmallWeakSpectra4.stabilization (h : SmallWeakSpectra4) : Stabilization4 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨degree k, fun x hu i hi => ?_⟩
  obtain ⟨y,hy,hd,N,hN⟩ := hu
  have heq := Input.encode_injective hy
  subst y
  by_cases hz : x.seq = 0
  · simp [hz]
  obtain ⟨M,e,o,hm,hr,he,ho⟩ := hk x hd (admissible_of_ultimate hd N hN) hz
  have h0 := he.stable N (fun j hj hneg =>
    (hN (2*j+x.E.order) (by omega)).not_gt ((hr.even_sign j).mpr hneg))
  have h1 := ho.stable N (fun j hj hneg =>
    (hN (2*j+1+x.E.order) (by omega)).not_gt ((hr.odd_sign j).mpr hneg))
  have h2 := (combined hd (le_refl (parityBound M)) le_rfl).trans
    ((Nat.pow_le_pow_right (by decide) (budget_le hm)).trans hi)
  unfold horizon at h2
  rw [max_self] at h2
  let j := (i - x.E.order)/2
  have hj : parityBound M ≤ j := by unfold j; omega
  have hij : i = 2*j+x.E.order ∨ i = 2*j+1+x.E.order := by unfold j; omega
  apply le_of_not_gt
  intro hi'
  rcases hij with hij|hij
  · exact h0 j hj ((hr.even_sign j).mp (hij ▸ hi'))
  · exact h1 j hj ((hr.odd_sign j).mp (hij ▸ hi'))

/-- In this route the ultimate-positivity filter decides the low-limit branch.
Its running time and the prefix machine are separate obligations. -/
theorem orderFour_of_weak_spectralData (hs : SmallWeakSpectra4)
    (hu : FiltersInOracleP posOracle Ultimate4) (hp : InPPosSLP Prefix4) :
    OrderFourPositivityInPPosSLP :=
  orderFour_of_ultimate hs.stabilization hu hp

end Recurrence.Effective
