import Recurrence.Positivity

/-!
# Effective eventual signs from explicit dominant-mode data

After factoring out the largest positive base, the leading polynomial
dominates its own lower terms and all remaining modes. The time bound is
uniform in a common dyadic size parameter. The proofs for real tails and
divergent baselines do not use logarithm estimates for algebraic phases.

The coefficient and ratio bounds are hypotheses on a finite expansion.
The connection to the bit sizes of roots of a raw recurrence is separate.
-/

noncomputable section

namespace Recurrence.Effective
open Tail FromRecurrence RealModes

/-- Common dyadic lower bound on the nonzero leading coefficient. -/
def margin (M : ℕ) : ℝ := 1 / 2^M

theorem margin_pos (M : ℕ) : 0 < margin M := by unfold margin; positivity

private theorem floor_size {M n : ℕ} (hn : transient M ≤ n) :
    8 * ((M:ℝ) + 1) * 2^M * 2^M ≤ (n:ℝ) := by
  have h : 8 * (M+1) * 2^M * 2^M ≤ n := calc
    _ ≤ 2^3 * 2^(M+1) * 2^M * 2^M := by
      have h1 : M+1 ≤ 2^(M+1) := Nat.lt_two_pow_self.le
      gcongr
      norm_num
    _ ≤ transient M := by
      rw [← pow_add, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      ring_nf
      omega
    _ ≤ n := hn
  exact_mod_cast h

private theorem one_le_index {M n : ℕ} (hn : transient M ≤ n) : 1 ≤ (n:ℝ) := by
  have hp : 0 < transient M := by unfold transient; positivity
  exact_mod_cast (show 1 ≤ n from hp.trans_le hn)

theorem envelope_margin {M n : ℕ} (hn : transient M ≤ n) :
    envelope M n < margin M / 8 := by
  have h₁ : gap M n ≤ margin M := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by simp) _
  have h₂ : margin M ≤ 1 := by
    simpa [margin] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := M))
  have h₃ : 0 ≤ gap M n := by unfold gap; positivity
  nlinarith [envelope_lt hn]

/-- The lower coefficients collectively consume at most one eighth of the
minimum leading term once the transient is over. -/
theorem lower_coefficients {M d n : ℕ} {a : ℕ → ℝ} (hd : d ≤ M)
    (ha : ∀ j < d, |a j| ≤ 2^M) (hn : transient M ≤ n) :
    |∑ j ∈ Finset.range d, a j * (n:ℝ)^j| ≤ margin M / 8 * (n:ℝ)^d := by
  cases d with
  | zero => simp; have := margin_pos M; positivity
  | succ e =>
    have hs : 8 * ((e:ℝ)+1) * 2^M * 2^M ≤ (n:ℝ) := by
      have he : (e:ℝ) + 1 ≤ M := by exact_mod_cast hd
      apply le_trans _ (floor_size hn)
      gcongr
      linarith
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range (e+1), (2:ℝ)^M * (n:ℝ)^e := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^j)]
        exact mul_le_mul (ha j hj') (pow_le_pow_right₀ (one_le_index hn) (Nat.le_of_lt_succ hj'))
          (by positivity) (by positivity)
      _ = (((e:ℝ)+1) * 2^M) * (n:ℝ)^e := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ (margin M / 8 * (n:ℝ)) * (n:ℝ)^e := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold margin
        field_simp
        linarith
      _ = _ := by rw [pow_succ]; ring

/-- The data for a normalized dominant polynomial and a finite list of
subdominant modes. Zero lower terms and an empty list are allowed. -/
structure Leading (ι : Type*) (A : ℕ → ℝ) (M : ℕ) where
  base : ℝ
  positive : 0 < base
  d : ℕ
  degree : d ≤ M
  lead : ℝ
  substantial : margin M ≤ |lead|
  lower : ℕ → ℝ
  lowerSize : ∀ j < d, |lower j| ≤ 2^M
  terms : Finset ι
  count : terms.card ≤ M
  coeff : ι → ℕ → ℝ
  size : ∀ i ∈ terms, ∀ j ≤ M, |coeff i j| ≤ 2^M
  ratio : ι → ℝ
  separated : ∀ i ∈ terms, 0 ≤ ratio i ∧ ratio i ≤ 1 - 1 / 2^M
  expansion : ∀ n, A n = base^n *
    (lead * (n:ℝ)^d + (∑ j ∈ Finset.range d, lower j * (n:ℝ)^j) +
      ∑ i ∈ terms, (∑ j ∈ Finset.range (M+1), coeff i j * (n:ℝ)^j) * (ratio i)^n)

namespace Leading
variable {ι : Type*} {A : ℕ → ℝ} {M n : ℕ} (p : Leading ι A M)

def scale (n : ℕ) := p.base^n * (margin M / 2 * (n:ℝ)^p.d)

/-- The quantitative margin is uniform in the sign of the leading coefficient. -/
theorem dominant (hn : transient M ≤ n) :
    (0 ≤ p.lead → p.scale n < A n) ∧ (p.lead < 0 → A n < -p.scale n) := by
  let R := fun (k : ℕ) => ∑ i ∈ p.terms,
    (∑ j ∈ Finset.range (M+1), p.coeff i j * (k:ℝ)^j) * (p.ratio i)^k
  have hr : |R n| < margin M / 8 := by
    have h := approaches_of_modes p.terms p.coeff p.ratio (A := R) (ℓ := 0)
      p.count p.size p.separated (by intro k; exact (zero_add _).symm) n hn
    rw [sub_zero] at h
    exact h.trans_lt (envelope_margin hn)
  have hr' : |R n| < margin M / 8 * (n:ℝ)^p.d := hr.trans_le
    (le_mul_of_one_le_right (by have := margin_pos M; positivity)
      (one_le_pow₀ (one_le_index hn)))
  have he := abs_lt.mp hr'
  have hl := abs_le.mp (lower_coefficients p.degree p.lowerSize hn)
  have h0 : 0 < p.base ^ n := pow_pos p.positive _
  have ht : 0 < margin M * (n:ℝ)^p.d := mul_pos (margin_pos _) (one_le_pow₀ (one_le_index hn)
    |>.trans_lt' zero_lt_one)
  have hc := mul_le_mul_of_nonneg_right p.substantial (by positivity : (0:ℝ) ≤ (n:ℝ)^p.d)
  rw [p.expansion]
  unfold scale
  constructor
  · intro hp
    rw [abs_of_nonneg hp] at hc
    apply mul_lt_mul_of_pos_left _ h0
    change _ < _ + R n
    linarith
  · intro hp
    rw [abs_of_neg hp] at hc
    rw [← mul_neg]
    apply mul_lt_mul_of_pos_left _ h0
    change _ + R n < _
    linarith

theorem scale_pos (hn : transient M ≤ n) : 0 < p.scale n := by
  have := one_le_index hn
  have hp := p.positive
  have hm := margin_pos M
  unfold scale
  positivity

theorem sign (hn : transient M ≤ n) : A n < 0 ↔ p.lead < 0 := by
  have h0 := p.scale_pos hn
  obtain ⟨h₁,h₂⟩ := p.dominant hn
  constructor
  · intro h
    exact lt_of_not_ge (fun hl => (not_lt_of_ge h.le) (h0.trans (h₁ hl)))
  · exact fun h => (h₂ h).trans (neg_neg_of_pos h0)

/-- A dominant base above one, or a nonconstant polynomial at base one. -/
def Growing : Prop := 1 + margin M ≤ p.base ∨ (1 ≤ p.base ∧ 0 < p.d)

private theorem large_power (hg : p.Growing) (hn : transient M ≤ n) :
    8 * (2:ℝ)^M ≤ p.base^n * (n:ℝ)^p.d := by
  have h2 : (1:ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  have h3 : 8 * (2:ℝ)^M * 2^M ≤ (n:ℝ) := by
    apply le_trans _ (floor_size hn)
    have hs : (8:ℝ) ≤ 8 * ((M:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
    gcongr
  have h1 : (1:ℝ) ≤ n := one_le_index hn
  rcases hg with h|⟨h,h'⟩
  · calc
      _ ≤ (n:ℝ) * margin M := by
        unfold margin
        rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        exact h3
      _ ≤ 1 + (n:ℝ) * margin M := by linarith
      _ ≤ (1 + margin M)^n := one_add_mul_le_pow (by linarith [margin_pos M]) _
      _ ≤ p.base^n := pow_le_pow_left₀ (by linarith [margin_pos M]) h _
      _ ≤ _ := le_mul_of_one_le_right (pow_nonneg p.positive.le _) (one_le_pow₀ h1)
  · calc
      _ ≤ 8 * (2:ℝ)^M * 2^M := le_mul_of_one_le_right (by positivity) h2
      _ ≤ (n:ℝ) := h3
      _ ≤ (n:ℝ)^p.d := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ p.d from h')
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h)

theorem large_scale (hg : p.Growing) (hn : transient M ≤ n) : 4 ≤ p.scale n := by
  have hs := p.large_power hg hn
  unfold scale margin
  field_simp
  linarith

/-- Either eventual magnitude condition in the existing cutoff theorem now
follows from the finite expansion. The angles are arbitrary. -/
theorem tailData (hg : p.Growing) (α β : ℝ) : TailData A α β M := by
  rcases le_or_gt 0 p.lead with h|h
  · left
    intro n hn
    exact (le_trans (by norm_num : (1:ℝ) ≤ 4) (p.large_scale hg hn)).trans
      ((p.dominant hn).1 h).le
  · right; left
    intro n hn
    exact ((p.dominant hn).2 h).trans_le (neg_le_neg
      ((by norm_num : (1:ℝ) ≤ 4).trans (p.large_scale hg hn)))

end Leading

/-- An identically zero sum needs no distinguished leading coefficient. -/
def RealExpansion (A : ℕ → ℝ) (M : ℕ) : Prop :=
  A = 0 ∨ Nonempty (Leading ℕ A M)

theorem RealExpansion.same_sign {A : ℕ → ℝ} {M j k : ℕ} (h : RealExpansion A M)
    (hj : transient M ≤ j) (hk : transient M ≤ k) : A j < 0 ↔ A k < 0 := by
  rcases h with rfl|hp
  · exact Iff.rfl
  · obtain ⟨p⟩ := hp
    exact (p.sign hj).trans (p.sign hk).symm

/-- Real-only case including the zero signal. -/
theorem real_certified {m : Model} {M : ℕ} (hb : m.b = 0)
    (he : RealExpansion (evaluate m.a) M) : Certified m (transient M + 1) := by
  refine .repeating _ _ (by decide) ?_
  intro i hi
  simpa only [Model.eval, hb, zero_mul, sub_zero] using
    he.same_sign (j := i+1) (by omega) hi

/-- Periodic case with given expansions on each residue class. -/
theorem residues_certified {m : Model} {M p : ℕ} (hp : 0 < p)
    (he : ∀ r < p, RealExpansion (fun n => m.eval (r + p*n)) M) :
    Certified m (p * transient M + p) := by
  refine .repeating _ _ hp ?_
  intro i hi
  have hn : transient M ≤ i / p := (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])
  have h := (he (i%p) (Nat.mod_lt _ hp)).same_sign (j := i/p+1) (by omega) hn
  simpa only [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.mod_add_div] using h

/-- Divergence with either sign. -/
theorem divergent_certified {m : Model} {M : ℕ} (hb : m.b = 1)
    {ι : Type*} (p : Leading ι (evaluate m.a) M) (hg : p.Growing) :
    Certified m (Tail.horizon M) :=
  .analytic M hb (p.tailData hg m.α m.β)

end Recurrence.Effective
