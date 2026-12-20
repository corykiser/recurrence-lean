import Recurrence.Effective
import Matveev.Statement
import Matveev.MahlerBound

/-!
Number-field instances for the phase hypotheses, and a homogeneous
return estimate with an exponent linear in the height parameter.
The imported number theory and the recurrence theorems use the same build.
-/

noncomputable section
namespace Recurrence.Effective
open Height Tail
variable {K : Type*} [Field K] [NumberField K]

theorem twoFactor_numberField (σ : K →+* ℂ) :
    TwoFactor σ logHeight₁ (Module.finrank ℚ K) := by
  intro a ha b A hA B hB hne
  have h := Matveev.matveev σ (n := 2) (by decide) a ha b A hA B
    (by intro i; simpa using hB i) hne
  simpa only [Matveev.C, Nat.cast_ofNat, show (2 : ℕ) + 4 = 6 by decide,
    show (2 : ℝ) + 1 = 3 by norm_num] using h

theorem phaseInputs_numberField (σ : K →+* ℂ) {u v : K} {T : ℕ}
    (hu : ‖σ u‖ = 1) (hv : ‖σ v‖ = 1)
    (hnt : ∀ q : ℕ, 0 < q → v ^ q ≠ 1)
    (hT : 4 ≤ T) (hD : 2 * (Module.finrank ℚ K)^2 ≤ T)
    (huT : logHeight₁ u ≤ (T : ℝ)) (hvT : logHeight₁ v ≤ (T : ℝ)) :
    PhaseInputs σ logHeight₁ (Module.finrank ℚ K) T u v := by
  let D := Module.finrank ℚ K
  have hd : 0 < D := Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < D := lt_of_lt_of_le zero_lt_one hd1
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  have hh : 1 / (1.5 * (D : ℝ) * (1 + Real.log D)) ≤ logHeight₁ v :=
    Matveev.MahlerBound.need_le_logHeight v hv0 hnt
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hd1
  have hden : 1.5 * (D : ℝ) * (1 + Real.log D) ≤ (T : ℝ) := by
    calc
      _ ≤ 1.5 * (D : ℝ) * D :=
        mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos hd0]) (by positivity)
      _ ≤ 2 * (D : ℝ)^2 := by nlinarith [sq_nonneg (D : ℝ)]
      _ ≤ (T : ℝ) := by exact_mod_cast hD
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hpos : 1 ≤ (T : ℝ) * logHeight₁ v := by
    have hh' : 1 / (T : ℝ) ≤ logHeight₁ v :=
      (one_div_le_one_div_of_le (by positivity) hden).trans hh
    rw [mul_comm]
    exact (div_le_iff₀ hTpos).mp hh'
  exact ⟨twoFactor_numberField σ, hd, hT, hu, hv, huT, hvT, hpos,
    fun n => logHeight₁_pow v n, logHeight₁_inv u⟩

/-- The rotation has infinite order and both factors have bounded relative
height. No linear forms or height inequalities appear as auxiliary hypotheses. -/
theorem cutoff_numberField (σ : K →+* ℂ) {u v : K} {M T : ℕ}
    (hu : ‖σ u‖ = 1) (hv : ‖σ v‖ = 1)
    (hnt : ∀ q : ℕ, 0 < q → v ^ q ≠ 1)
    (hT : 4 ≤ T) (hD : 2 * (Module.finrank ℚ K)^2 ≤ T)
    (huT : logHeight₁ u ≤ (T : ℝ)) (hvT : logHeight₁ v ≤ (T : ℝ))
    (hM : stepExponent (Module.finrank ℚ K) T ≤ M) (hTM : T ≤ M)
    {ι : Type*} (s : Finset ι) (c : ι → ℕ → ℝ) (b : ι → ℝ)
    {A : ℕ → ℝ} {ℓ : ℝ}
    (hcard : s.card ≤ M) (hc : ∀ i ∈ s, ∀ j ≤ M, |c i j| ≤ 2^M)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 - 1 / 2^M)
    (hexp : ∀ n, A n = ℓ + ∑ i ∈ s,
      (∑ j ∈ Finset.range (M+1), c i j * (n:ℝ)^j) * (b i)^n)
    (hℓ : ℓ ≠ 1 → 1 / (2:ℝ)^M ≤ |ℓ - 1|) :
    (∃ n : ℕ, A n - (σ u * σ v ^ n).re < 0) ↔
      ∃ n : ℕ, n < 2^((M+10)^2+1) ∧ A n - (σ u * σ v ^ n).re < 0 := by
  have p := phaseInputs_numberField σ hu hv hnt hT hD huT hvT
  constructor
  · intro h
    obtain ⟨n, hn, hn'⟩ := (p.cutoff s c b hM hTM hcard hc hb hexp hℓ).mp h
    exact ⟨n, hn.trans_le (horizon_bit_bound M), hn'⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

end Recurrence.Effective
