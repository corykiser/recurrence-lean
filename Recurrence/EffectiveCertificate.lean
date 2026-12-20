import Recurrence.HorizonMachine
import Recurrence.Effective
import Recurrence.EffectiveModes
import Recurrence.Complexity

/-!
# A single order-four horizon from finite spectral data

The two parity certificates may have different spectral shapes. A common
size bound M controls their horizons. In particular, a polynomial upper
bound on M in the input length gives an explicit uniform exponent.
-/

noncomputable section
namespace Recurrence.Effective

open FromRecurrence RealModes

/-- A constant and a list of subdominant polynomial-exponential terms. -/
structure Baseline (A : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) where
  terms : Finset ℕ
  count : terms.card ≤ M
  coeff : ℕ → ℕ → ℝ
  size : ∀ i ∈ terms, ∀ j ≤ M, |coeff i j| ≤ 2^M
  ratio : ℕ → ℝ
  separated : ∀ i ∈ terms, 0 ≤ ratio i ∧ ratio i ≤ 1 - 1 / 2^M
  expansion : ∀ n, A n = ℓ +
    ∑ i ∈ terms, (∑ j ∈ Finset.range (M+1), coeff i j * (n:ℝ)^j) * (ratio i)^n

namespace Baseline

variable {A : ℕ → ℝ} {ℓ : ℝ} {M : ℕ} (p : Baseline A ℓ M)
include p

theorem high (hℓ : 1 + margin M ≤ ℓ) (α β : ℝ) : Tail.TailData A α β M := by
  left
  intro n hn
  have ha := Tail.approaches_of_modes p.terms p.coeff p.ratio p.count p.size p.separated
    p.expansion n hn
  linarith [(abs_le.mp ha).1, envelope_margin hn, margin_pos M]

theorem nonnegative (hℓ : 1 ≤ ℓ) (hc : ∀ i ∈ p.terms, ∀ j ≤ M, 0 ≤ p.coeff i j)
    (α β : ℝ) : Tail.TailData A α β M := by
  left
  intro n _
  rw [p.expansion n]
  apply le_add_of_le_of_nonneg hℓ
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg _ (pow_nonneg (p.separated i hi).1 _)
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (hc i hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity)

theorem rotating {K : Type*} [Field K] {σ : K →+* ℂ} {h : K → ℝ} {D T : ℕ} {u v : K}
    (ph : PhaseInputs σ h D T u v) (hM : stepExponent D T ≤ M) (hT : T ≤ M)
    (hℓ : ℓ ≠ 1 → margin M ≤ |ℓ - 1|) :
    Tail.TailData A (-Tail.turns (σ v)) (Tail.turns (σ u)) M :=
  .inr (.inr ⟨ℓ, ph.finiteLimit p.terms p.coeff p.ratio hM hT p.count p.size
    p.separated p.expansion hℓ⟩)

end Baseline

/-- The real and divergent cases need no lower bound for a rotating phase.
The same is true for a high baseline or a nonnegative critical remainder. -/
inductive SpectralData (m : Model) (M : ℕ) : Prop where
  | real (hb : m.b = 0) (he : RealExpansion (evaluate m.a) M)
  | residues (p : ℕ) (hp : 0 < p) (hp' : p ≤ 2^M)
      (he : ∀ r < p, RealExpansion (fun n => m.eval (r + p*n)) M)
  | divergent (hb : m.b = 1) (p : Leading ℕ (evaluate m.a) M) (hg : p.Growing)
  | high (hb : m.b = 1) (ℓ : ℝ) (p : Baseline (evaluate m.a) ℓ M)
      (hℓ : 1 + margin M ≤ ℓ)
  | nonnegative (hb : m.b = 1) (ℓ : ℝ) (p : Baseline (evaluate m.a) ℓ M)
      (hℓ : 1 ≤ ℓ) (hc : ∀ i ∈ p.terms, ∀ j ≤ M, 0 ≤ p.coeff i j)
  | rotating (hb : m.b = 1) (ℓ : ℝ) (p : Baseline (evaluate m.a) ℓ M)
      {K : Type} [Field K] {σ : K →+* ℂ} {h : K → ℝ} {D T : ℕ} {u v : K}
      (ph : PhaseInputs σ h D T u v) (hM : stepExponent D T ≤ M) (hT : T ≤ M)
      (hℓ : ℓ ≠ 1 → margin M ≤ |ℓ - 1|)
      (hα : m.α = -Tail.turns (σ v)) (hβ : m.β = Tail.turns (σ u))

def parityBound (M : ℕ) := 2^(2*(M+10)^2+1)

theorem analytic_bound (M : ℕ) : Tail.horizon M ≤ parityBound M :=
  (Tail.horizon_bit_bound M).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- The real and periodic branches need only a linear number of bits. -/
theorem periodic_linear_bound {M p : ℕ} (h : p ≤ 2^M) :
    p * Tail.transient M + p ≤ 2^(9*M+17) := by
  have ht : 0 < Tail.transient M := by unfold Tail.transient; positivity
  have hp := Nat.le_mul_of_pos_right p ht
  have h₁ := Nat.mul_le_mul_right (Tail.transient M) h
  unfold Tail.transient at *
  rw [← pow_add] at h₁
  rw [show 9*M+17 = M + (16+8*M) + 1 by omega, pow_succ]
  omega

theorem periodic_bound {M p : ℕ} (h : p ≤ 2^M) :
    p * Tail.transient M + p ≤ parityBound M :=
  (periodic_linear_bound h).trans (Nat.pow_le_pow_right (by decide) (by ring_nf; omega))

theorem SpectralData.certified {m : Model} {M : ℕ} (h : SpectralData m M) :
    ∃ K ≤ parityBound M, Certified m K := by
  cases h with
  | real hb he =>
    refine ⟨_, ?_, real_certified hb he⟩
    simpa using periodic_bound (M := M) (p := 1) (one_le_pow₀ (by decide))
  | residues p hp hp' he => exact ⟨_, periodic_bound hp', residues_certified hp he⟩
  | divergent hb p hg => exact ⟨_, analytic_bound M, divergent_certified hb p hg⟩
  | high hb ℓ p hℓ => exact ⟨_, analytic_bound M, .analytic M hb (p.high hℓ _ _)⟩
  | nonnegative hb ℓ p hℓ hc =>
    exact ⟨_, analytic_bound M, .analytic M hb (p.nonnegative hℓ hc _ _)⟩
  | rotating hb ℓ p ph hM hT hℓ hα hβ =>
    refine ⟨_, analytic_bound M, .analytic M hb ?_⟩
    rw [hα, hβ]
    exact p.rotating ph hM hT hℓ

/-- The bit exponent after both parity cutoffs, including the order-four
initial transient and rounding to a power of two. -/
def budget (M : ℕ) := 2*(M+10)^2+4

theorem combined {d M K₀ K₁ : ℕ} (hd : d ≤ 4)
    (he : K₀ ≤ parityBound M) (ho : K₁ ≤ parityBound M) :
    horizon d K₀ K₁ ≤ 2^budget M := by
  have h : 0 < parityBound M := by unfold parityBound; positivity
  have heq : 2^budget M = parityBound M * 8 := by
    unfold budget parityBound
    rw [show 2*(M+10)^2+4 = 2*(M+10)^2+1+3 by omega, pow_add, show (2:ℕ)^3 = 8 by decide]
  rw [heq]
  unfold horizon
  omega

/-- The contribution of the tail argument to the degree of a uniform
single-exponential upper bound. -/
def degree (k : ℕ) : ℕ := (k+4)*2+3

theorem budget_le {M L k : ℕ} (h : M ≤ (L+2)^k) :
    budget M ≤ (L+2)^degree k := by
  have h1 : 0 < (L+2)^k := by positivity
  have h2 : 16 ≤ (L+2)^4 := (Nat.pow_le_pow_left (by omega : 2 ≤ L+2) 4)
  have h3 : M + 10 ≤ (L+2)^(k+4) := by
    rw [pow_add]
    have hh := Nat.mul_le_mul_left ((L+2)^k) h2
    omega
  have h4 := Nat.pow_le_pow_left h3 2
  have h5 : 8 ≤ (L+2)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ L+2) 3
  have h6 := Nat.mul_le_mul_left (((L+2)^(k+4))^2) h5
  have h7 : 0 < ((L+2)^(k+4))^2 := by positivity
  unfold degree budget
  rw [pow_add, pow_mul]
  omega

theorem certificates {d M : ℕ} {e o : Model} (hd : d ≤ 4)
    (he : SpectralData e M) (ho : SpectralData o M) :
    ∃ K₀ K₁, Certified e K₀ ∧ Certified o K₁ ∧ horizon d K₀ K₁ ≤ 2^budget M := by
  obtain ⟨K₀, h0, hc0⟩ := he.certified
  obtain ⟨K₁, h1, hc1⟩ := ho.certified
  exact ⟨K₀, K₁, hc0, hc1, combined hd h0 h1⟩

open Complexity

theorem prepared {x : Input} {e o : Model} {M k H : ℕ} (hd : x.E.order ≤ 4)
    (ha : Admissible x) (hr : Represents x.seq x.E.order e o)
    (he : SpectralData e M) (ho : SpectralData o M)
    (hm : M ≤ (x.encode.length+2)^k) (hh : 2^((x.encode.length+2)^degree k) ≤ H) :
    Prepared x.encode (pack x H) := by
  obtain ⟨K₀,K₁,hc0,hc1,hb⟩ := certificates hd he ho
  exact ⟨x,H,e,o,K₀,K₁,rfl,hd,ha,rfl,hr,hc0,hc1,
    hb.trans ((Nat.pow_le_pow_right (by decide) (budget_le hm)).trans hh)⟩


theorem degree_le (k : ℕ) : degree k ≤ 2^(k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+4 = k+4+1 by omega, pow_succ]
    unfold degree at *
    omega

theorem machine_bound {M L k : ℕ} (h : M ≤ (L+2)^k) :
    2^budget M ≤ HorizonMachine.bound (k+4) L :=
  (Nat.pow_le_pow_right (by decide) (budget_le h)).trans
    (HorizonMachine.dominates (degree_le k) L)

theorem machine_certificates {d M L k : ℕ} {e o : Model} (hd : d ≤ 4)
    (he : SpectralData e M) (ho : SpectralData o M) (hm : M ≤ (L+2)^k) :
    ∃ K₀ K₁, Certified e K₀ ∧ Certified o K₁ ∧
      horizon d K₀ K₁ ≤ HorizonMachine.bound (k+4) L := by
  obtain ⟨K₀,K₁,hc0,hc1,hb⟩ := certificates hd he ho
  exact ⟨K₀,K₁,hc0,hc1,hb.trans (machine_bound hm)⟩

/-- A fixed increase of four in the machine construction depth suffices. -/
theorem prepared_machine {x : Input} {e o : Model} {M k : ℕ} (hd : x.E.order ≤ 4)
    (ha : Admissible x) (hr : Represents x.seq x.E.order e o)
    (he : SpectralData e M) (ho : SpectralData o M) (hm : M ≤ (x.encode.length+2)^k) :
    Prepared x.encode (pack x (HorizonMachine.bound (k+4) x.encode.length)) :=
  prepared hd ha hr he ho hm (HorizonMachine.dominates (degree_le k) _)

end Recurrence.Effective
