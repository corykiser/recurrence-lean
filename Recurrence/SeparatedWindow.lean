import Recurrence.ConcreteBounds
import Recurrence.MatchedModelSpec

/-!
# A linear witness window from homogeneous separation

Only a nonperiodic parity model with limit strictly between zero and one requires
a new estimate. The hypothesis concerns powers of the squared direction
of an actual characteristic root. It involves neither the target phase
nor any inhomogeneous approximation. All other branches use the existing
bounds without any strengthening of the number-field estimates.
-/

namespace Recurrence.Effective
open Complexity FromRecurrence OrderFour RealModes

/-- A strict subcritical rotation tracking the signs of one parity of the
actual shifted sequence. The other parity may have a different shape. -/
def LowRoot (x : Input) (z : ℂ) (M : ℕ) : Prop :=
  ∃ (m : Model) (a : ℕ) (ℓ : ℝ), a ≤ 1 ∧ ModelData x 600 m ∧
    (∀ k, x.seq (2*k+a+x.E.order) < 0 ↔ m.eval k < 0) ∧
    m.b = 1 ∧ m.α = -Tail.turns (step z) ∧ 0 < ℓ ∧ ℓ < 1 ∧
    Tail.FiniteLimit (evaluate m.a) m.α m.β ℓ M

/-- The extra homogeneous estimate is needed only on low roots. The
exponent and the tested powers have bit budgets linear in the input size. -/
def LowRootSeparation4 (C : ℕ) : Prop :=
  ∀ x : Input, x.E.order ≤ 4 → Admissible x →
    ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z ≠ 0 →
      (∀ p : ℕ, 0 < p → step z ^ p ≠ 1) →
      let M := spectralConstant * (x.encode.length+1)
      LowRoot x z M → ∀ p : ℕ, 0 < p → p ≤ Tail.netSize M →
        1 ≤ (2:ℝ)^(C*(M+1)) * ‖step z ^ p - 1‖

private theorem root_chord {z : ℂ} (hz : z ≠ 0) (p : ℕ) :
    Tail.chord (p * (-Tail.turns (step z))) = ‖step z ^ p - 1‖ := by
  have hu : ‖step z‖ = 1 := by rw [step, norm_pow, direction_unit hz, one_pow]
  simpa [Tail.turns, Tail.chord] using phase_chord (z := 1) norm_one hu p

/-- The finite chord estimate already excludes all torsion in this
branch. The order bound turns a putative long period into a short one. -/
private theorem low_infinite {x : Input} (hd : x.E.order ≤ 4) {z : ℂ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) (hz0 : z ≠ 0)
    {A : ℕ → ℝ} {α β ℓ : ℝ} {M : ℕ} (hM : 3 ≤ M)
    (ha : α = -Tail.turns (step z)) (hl : ℓ < 1)
    (hf : Tail.FiniteLimit A α β ℓ M) :
    ∀ p : ℕ, 0 < p → step z ^ p ≠ 1 := by
  intro p hp he
  obtain ⟨k,hk,hk',he'⟩ := step_period_bound x hd hz ⟨p,hp,he⟩
  have hkM : k ≤ Tail.netSize M :=
    hk'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ M+6 by omega))
  have hh := hf.belowOne hl k hk hkM
  rw [ha, root_chord hz0, he', sub_self, norm_zero] at hh
  exact (not_le_of_gt (show 0 < Tail.gap M k by unfold Tail.gap; positivity)) hh

private theorem size_low (M T : ℕ) :
    Tail.transient M + 8 * 2^T * Tail.netSize M ≤ 2^(9*M+17+T) := by
  have ht : Tail.transient M ≤ 2^(9*M+16+T) := by
    unfold Tail.transient
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr : 8 * 2^T * Tail.netSize M ≤ 2^(9*M+16+T) := by
    rw [show (8:ℕ) = 2^3 by decide, Tail.netSize, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 9*M+17+T = (9*M+16+T)+1 by omega, pow_succ]
  omega

/-- For a nonpositive limit, a fixed net of size eight is enough. The
existing homogeneous estimate at those eight powers gives a linear bound. -/
theorem nonpositive_limit_witness {A : ℕ → ℝ} {α β ℓ : ℝ} {M : ℕ}
    (h : Tail.FiniteLimit A α β ℓ M) (hl : ℓ ≤ 0) :
    ∃ n < 2^(9*M+17), Tail.value A α β n < 0 := by
  have hs : ∀ p : ℕ, 0 < p → p ≤ 8 →
      1 ≤ ((2^(4*M) : ℕ) : ℝ) * Tail.chord (p*α) := by
    intro p hp hp'
    have hnet : p ≤ Tail.netSize M :=
      hp'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ M+6 by omega))
    have hg := h.belowOne (hl.trans_lt zero_lt_one) p hp hnet
    push_cast
    rw [mul_comm]
    apply (div_le_iff₀ (by positivity)).mp
    refine le_trans ?_ hg
    unfold Tail.gap
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_mul]
    have hp8 : (p:ℝ) ≤ 8 := by exact_mod_cast hp'
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have ha : ∀ j ≥ Tail.transient M, A j ≤ 1 - 32 / ((8 : ℕ) : ℝ)^2 := by
    intro j hj
    have h₁ := (abs_le.mp (h.approaches j hj)).2
    have h₂ := Tail.envelope_lt_half_margin hj
    have h₃ : 1 / (2:ℝ)^(M+1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (le_self_pow₀ (by norm_num) (by omega))
    norm_num
    linarith
  obtain ⟨n,_,hn,hneg⟩ := Tail.subcritical_failure (β := β) (by decide : 0 < 8) hs ha
  refine ⟨n,hn.trans_le ?_,hneg⟩
  have ht : Tail.transient M ≤ 2^(9*M+16) := by
    unfold Tail.transient
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr : 8 * 2^(4*M) * 8 ≤ 2^(9*M+16) := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 9*M+17 = 9*M+16+1 by omega, pow_succ]
  omega

/-- A model-level statement allowing the homogeneous bound 2^T to be
chosen independently of the coefficient budget M. -/
theorem analytic_witness_of_separation {m : Model} {M T : ℕ} (hb : m.b = 1)
    (ht : Tail.TailData (evaluate m.a) m.α m.β M)
    (hs : ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → Tail.FiniteLimit (evaluate m.a) m.α m.β ℓ M →
      ∀ p : ℕ, 0 < p → p ≤ Tail.netSize M → 1 ≤ (2:ℝ)^T * Tail.chord (p * m.α))
    (hn : ∃ n, m.eval n < 0) : ∃ n < 2^(9*M+17+T), m.eval n < 0 := by
  have he (n : ℕ) : m.eval n = Tail.value (evaluate m.a) m.α m.β n := by
    rw [Model.eval, hb, one_mul]
    rfl
  simp only [he] at hn ⊢
  obtain ⟨n,hn⟩ := hn
  have ht' : Tail.transient M < 2^(9*M+17+T) := by
    apply lt_of_lt_of_le _ (size_low M T)
    exact Nat.lt_add_of_pos_right (by unfold Tail.netSize; positivity)
  by_cases hn' : n < Tail.transient M
  · exact ⟨n, hn'.trans ht', hn⟩
  have hlate := le_of_not_gt hn'
  rcases ht with h | h | ⟨ℓ,h⟩
  · have hw : Tail.wave (m.β - n * m.α) ≤ 1 := Real.cos_le_one _
    exact False.elim ((not_lt.mpr (sub_nonneg.mpr (hw.trans (h n hlate)))) hn)
  · have hw : -1 ≤ Tail.wave (m.β - Tail.transient M * m.α) := Real.neg_one_le_cos _
    exact ⟨Tail.transient M, ht', sub_neg.mpr ((h _ le_rfl).trans_le hw)⟩
  · rcases lt_or_ge ℓ 1 with hl | hl
    · by_cases hpos : 0 < ℓ
      · exact low_hit h hpos hl
      obtain ⟨k,hk,hk'⟩ := nonpositive_limit_witness h (le_of_not_gt hpos)
      exact ⟨k,hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),hk'⟩
    · exact False.elim ((Tail.high_limit_positive h hl hlate).not_gt hn)
  where
    low_hit {ℓ : ℝ} (h : Tail.FiniteLimit (evaluate m.a) m.α m.β ℓ M)
        (hpos : 0 < ℓ) (hl : ℓ < 1) :
        ∃ n < 2^(9*M+17+T), Tail.value (evaluate m.a) m.α m.β n < 0 := by
      have hg := h.separated hl.ne
      rw [abs_of_neg (sub_neg.mpr hl)] at hg
      have ha : ∀ j ≥ Tail.transient M, evaluate m.a j ≤ 1 - 32 / (Tail.netSize M : ℝ)^2 := by
        intro j hj
        have h₁ := (abs_le.mp (h.approaches j hj)).2
        have h₂ := Tail.envelope_lt_half_margin hj
        have h₃ := Tail.net_margin M
        rw [pow_succ (2:ℝ) M, div_mul_eq_div_div] at h₂ h₃
        linarith
      have hj : 0 < Tail.netSize M := by unfold Tail.netSize; positivity
      obtain ⟨k,_,hk,hk'⟩ := Tail.subcritical_failure (β := m.β) (B := 2^T) (α := m.α)
        hj (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs ℓ hpos hl h) ha
      exact ⟨k,hk.trans_le (size_low M T),hk'⟩

theorem SpectralData.witness_of_separation {m : Model} {M T : ℕ} (h : SpectralData m M)
    (hs : m.b = 1 → ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → Tail.FiniteLimit (evaluate m.a) m.α m.β ℓ M →
      ∀ p : ℕ, 0 < p → p ≤ Tail.netSize M → 1 ≤ (2:ℝ)^T * Tail.chord (p * m.α))
    (hn : ∃ n, m.eval n < 0) : ∃ n < 2^(9*M+17+T), m.eval n < 0 := by
  have hlarge : (2:ℕ)^(9*M+17) ≤ 2^(9*M+17+T) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  cases h with
  | real hb he =>
    obtain ⟨n,hk,hneg⟩ := (real_certified hb he).cutoff.mp hn
    have hk' : Tail.transient M + 1 ≤ 2^(9*M+17) := by
      simpa using periodic_linear_bound (M := M) (p := 1) (one_le_pow₀ (by decide))
    exact ⟨n,hk.trans_le (hk'.trans hlarge),hneg⟩
  | residues p hp hp' he =>
    obtain ⟨n,hk,hneg⟩ := (residues_certified hp he).cutoff.mp hn
    exact ⟨n,hk.trans_le ((periodic_linear_bound hp').trans hlarge),hneg⟩
  | divergent hb p hg =>
    exact analytic_witness_of_separation hb (p.tailData hg _ _) (hs hb) hn
  | high hb ℓ p hℓ =>
    exact analytic_witness_of_separation hb (p.high hℓ _ _) (hs hb) hn
  | nonnegative hb ℓ p hℓ hc =>
    exact analytic_witness_of_separation hb (p.nonnegative hℓ hc _ _) (hs hb) hn
  | rotating hb ℓ p ph hM hT hℓ hα hβ =>
    refine analytic_witness_of_separation hb ?_ (hs hb) hn
    rw [hα,hβ]
    exact p.rotating ph hM hT hℓ

private theorem spectral_size (x : Input) :
    spectralConstant * (x.encode.length+1) = sizeBudget (residueDepth 600) x := by
  unfold sizeBudget heightBudget spectralConstant
  exact Nat.mul_assoc _ _ _

private theorem spectral_min (x : Input) :
    3 ≤ spectralConstant * (x.encode.length+1) ∧
    x.encode.length+1 ≤ spectralConstant * (x.encode.length+1) := by
  rw [spectral_size]
  have h₁ := heightBudget_min (residueDepth 600) x
  have h₂ := sizeBudget_ge (residueDepth 600) x
  have h₃ : x.encode.length+1 ≤ heightBudget (residueDepth 600) x := by
    unfold heightBudget
    exact Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem root_window {C M : ℕ} (h : LowRootSeparation4 C)
    {x : Input} (hd : x.E.order ≤ 4) (ha : Admissible x)
    (hM : M = spectralConstant * (x.encode.length+1))
    {m : Model} (hm : ModelData x 600 m) {a : ℕ} (ha' : a ≤ 1)
    (hs : ∀ k, x.seq (2*k+a+x.E.order) < 0 ↔ m.eval k < 0)
    (hn : ∃ n, m.eval n < 0) :
    ∃ n < 2^(9*M+17+C*(M+1)), m.eval n < 0 := by
  have hspectral : SpectralData m M := by
    rw [hM, spectral_size]
    exact hm.spectral numberFieldEstimate hd
  refine hspectral.witness_of_separation ?_ hn
  intro hb ℓ hpos hl hf p hp hpM
  have hrot : ∃ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z ≠ 0 ∧
      m.α = -Tail.turns (step z) := by
    cases hm with
    | real hzero _ => exact False.elim (zero_ne_one (hzero.symm.trans hb))
    | @pair z _ _ _ hz hz0 _ _ _ hα _ _ => exact ⟨z,hz,hz0,hα⟩
  obtain ⟨z,hz,hz0,hα⟩ := hrot
  have hM' : 3 ≤ M := (spectral_min x).1.trans_eq hM.symm
  have hnt := low_infinite hd hz hz0 hM' hα hl hf
  have hlow : LowRoot x z M := ⟨m,a,ℓ,ha',hm,hs,hb,hα,hpos,hl,hf⟩
  rw [hα, root_chord hz0]
  subst M
  exact h x hd ha z hz hz0 hnt hlow p hp hpM

private theorem merge_windows {x : Input} {e o : Model} {K : ℕ}
    (hr : Represents x.seq x.E.order e o)
    (he : (∃ n, e.eval n < 0) → ∃ n < K, e.eval n < 0)
    (ho : (∃ n, o.eval n < 0) → ∃ n < K, o.eval n < 0)
    (hn : ∃ i, x.seq i < 0) :
    ∃ i < x.E.order + 2*K, x.seq i < 0 := by
  obtain ⟨i,hi⟩ := hn
  by_cases h : i < x.E.order
  · exact ⟨i, by omega, hi⟩
  let k := (i-x.E.order)/2
  have hk : i = 2*k+x.E.order ∨ i = 2*k+1+x.E.order := by unfold k; omega
  rcases hk with hj | hj
  · obtain ⟨n,hn,hneg⟩ := he ⟨k,(hr.even_sign k).mp (hj ▸ hi)⟩
    exact ⟨2*n+x.E.order, by omega, (hr.even_sign n).mpr hneg⟩
  · obtain ⟨n,hn,hneg⟩ := ho ⟨k,(hr.odd_sign k).mp (hj ▸ hi)⟩
    exact ⟨2*n+1+x.E.order, by omega, (hr.odd_sign n).mpr hneg⟩

/-- The additive constant also covers the exceptional spectrum. -/
def separatedConstant (A C : ℕ) := 9*A + C*(A+1) + 260

private theorem expand_window {A C L d M : ℕ} (hd : d ≤ 4) (hM : M = A*(L+1)) :
    d + 2*2^(9*M+17+C*(M+1)) ≤ 2^(separatedConstant A C*(L+1)) := by
  have he : 9*M+17+C*(M+1)+3 ≤ separatedConstant A C*(L+1) := by
    rw [hM, separatedConstant]
    ring_nf
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) he)
  rw [pow_add _ _ 3, show (2:ℕ)^3 = 8 by decide]
  have hp : 0 < 2^(9*M+17+C*(M+1)) := by positivity
  omega

private theorem witness_from_windows {C : ℕ} (x : Input) (hd : x.E.order ≤ 4)
    (hn : ∃ i, x.seq i < 0)
    (h : Admissible x → x.seq ≠ 0 →
      let M := spectralConstant * (x.encode.length+1)
      ∃ i < x.E.order + 2*2^(9*M+17+C*(M+1)), x.seq i < 0) :
    ∃ i < 2^(separatedConstant spectralConstant C * (x.encode.length+1)), x.seq i < 0 := by
  by_cases ha : Admissible x
  · have hx : x.seq ≠ 0 := by
      intro h0
      obtain ⟨i,hi⟩ := hn
      simp [h0] at hi
    obtain ⟨i,hi,hneg⟩ := h ha hx
    exact ⟨i, hi.trans_le (expand_window (A := spectralConstant) hd rfl), hneg⟩
  · obtain ⟨i,hi,hneg⟩ := exceptional_witness x hd ha
    have hc : 260 ≤ separatedConstant spectralConstant C := Nat.le_add_left _ _
    exact ⟨i,hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc)),hneg⟩

/-- The only extra estimate is homogeneous separation strictly between
zero and one, on finitely many powers of actual characteristic directions. -/
theorem LowRootSeparation4.witness {C : ℕ} (h : LowRootSeparation4 C)
    (x : Input) (hd : x.E.order ≤ 4) (hn : ∃ i, x.seq i < 0) :
    ∃ i < 2^(separatedConstant spectralConstant C * (x.encode.length+1)), x.seq i < 0 := by
  apply witness_from_windows x hd hn
  intro ha hx M
  obtain ⟨e,o,hr,he,ho⟩ := arithmetic_models x hd ha hx
  exact merge_windows hr
    (root_window h hd ha (M := M) rfl he (a := 0) (by decide) hr.even_sign)
    (root_window h hd ha (M := M) rfl ho (a := 1) le_rfl hr.odd_sign) hn

theorem linearWitness4_of_separation {C : ℕ} (h : LowRootSeparation4 C) :
    ∃ B : ℕ, ∀ x : Input, x.E.order ≤ 4 → (∃ i, x.seq i < 0) →
      ∃ i < 2^(B*(x.encode.length+1)), x.seq i < 0 :=
  ⟨_, h.witness⟩

/-- A simpler sufficient condition with no reference to parity models.
The exponent adds the size of the input word to the bits of the power. -/
def AdditiveRootSeparation4 (D : ℕ) : Prop :=
  ∀ x : Input, x.E.order ≤ 4 → Admissible x →
    ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, z ≠ 0 →
      (∀ p : ℕ, 0 < p → step z ^ p ≠ 1) → ∀ p : ℕ, 0 < p →
        1 ≤ (2:ℝ)^(D*(x.encode.length+1+p.bits.length)) * ‖step z ^ p - 1‖

private theorem additive_power {D M p : ℕ} {x : Input}
    (hM : M = spectralConstant * (x.encode.length+1)) (hpM : p ≤ Tail.netSize M) :
    (2:ℝ)^(D*(x.encode.length+1+p.bits.length)) ≤ 2^(D*7*(M+1)) := by
  have hlen : x.encode.length+1 ≤ M := (spectral_min x).2.trans_eq hM.symm
  have hb : p.bits.length ≤ M+7 := Plateau.digit_bound
    (hpM.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (show M+6 < M+7 by omega)))
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.mul_assoc D 7]
  exact Nat.mul_le_mul_left D (by omega)

theorem AdditiveRootSeparation4.low {D : ℕ} (h : AdditiveRootSeparation4 D) :
    LowRootSeparation4 (D * 7) := by
  intro x hd ha z hz hz0 hnt M _ p hp hpM
  exact (h x hd ha z hz hz0 hnt p hp).trans
    (mul_le_mul_of_nonneg_right (additive_power rfl hpM) (norm_nonneg _))

theorem linearWitness4_of_additive {D : ℕ} (h : AdditiveRootSeparation4 D) :
    ∃ B : ℕ, ∀ x : Input, x.E.order ≤ 4 → (∃ i, x.seq i < 0) →
      ∃ i < 2^(B*(x.encode.length+1)), x.seq i < 0 :=
  linearWitness4_of_separation h.low

private theorem matched_window {C M : ℕ} (h : MatchedRootSeparation4 C)
    {x : Input} (hd : x.E.order ≤ 4) (ha : Admissible x)
    (hM : M = spectralConstant * (x.encode.length+1))
    {m : Model} (hm : ModelData x 600 m) (hmatch : Matches x m)
    (hn : ∃ n, m.eval n < 0) :
    ∃ n < 2^(9*M+17+C*7*(M+1)), m.eval n < 0 := by
  have hspectral : SpectralData m M := by
    rw [hM, spectral_size]
    exact hm.spectral numberFieldEstimate hd
  refine hspectral.witness_of_separation ?_ hn
  intro hb ℓ hpos hl hf p hp hpM
  obtain ⟨z,hz,hi,hα,r,hr,he⟩ := hmatch hb ℓ hpos hl (hM ▸ hf)
  have hz0 : z ≠ 0 := by rintro rfl; exact hi rfl
  have hM' : 3 ≤ M := (spectral_min x).1.trans_eq hM.symm
  have hnt := low_infinite hd hz hz0 hM' hα hl hf
  rw [hα, root_chord hz0]
  exact (h x hd ha z hz hi hnt r hr he p hp).trans
    (mul_le_mul_of_nonneg_right (additive_power hM hpM) (norm_nonneg _))

/-- With matching models the additive power estimate is needed only
when a real root and a nonreal root share the same modulus. -/
theorem linearWitness4_of_matched {C : ℕ} (hm : HasMatchedModels4)
    (hs : MatchedRootSeparation4 C) :
    ∃ B : ℕ, ∀ x : Input, x.E.order ≤ 4 → (∃ i, x.seq i < 0) →
      ∃ i < 2^(B*(x.encode.length+1)), x.seq i < 0 := by
  refine ⟨separatedConstant spectralConstant (C*7), fun x hd hn => ?_⟩
  apply witness_from_windows x hd hn
  intro ha hx M
  obtain ⟨e,o,hr,he,ho,he',ho'⟩ := hm x hd ha hx
  exact merge_windows hr (matched_window hs hd ha (M := M) rfl he he')
    (matched_window hs hd ha (M := M) rfl ho ho') hn

end Recurrence.Effective
