import Recurrence.MatrixDynamicsSafety

/-!
# Rational expected-reward thresholds for a fixed policy

Rows of the transition matrix are probability distributions. At time n
the expected instantaneous reward is the dot product of the state law
after n steps with the reward vector. Subtracting a constant from every
state reward preserves the dimension because the state law has mass one.

A stationary randomized policy fixes a transition matrix and a reward
vector. The results concern the expected reward at every time, including
time zero. They make no claim about individual sample paths or choosing
a policy.
-/

namespace Recurrence.MatrixDynamics.Markov

open Matrix

variable {d k a : ℕ}

/-- A probability distribution with exact rational weights. -/
structure Distribution (d : ℕ) where
  mass : Vec d
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

/-- Unit mass at a chosen state or action. -/
def point (i : Fin d) : Distribution d where
  mass := fun j => if j = i then 1 else 0
  nonneg := by intro j; split <;> simp
  total := by simp

/-- A finite row-stochastic transition matrix. -/
structure Chain (d : ℕ) where
  transition : Mat d d
  nonneg : ∀ i j, 0 ≤ transition i j
  row_sum : ∀ i, ∑ j, transition i j = 1

/-- State law after n transitions, with the initial distribution at n = 0. -/
def stateLaw (M : Chain d) (μ : Distribution d) (n : ℕ) : Vec d :=
  μ.mass ᵥ* (M.transition ^ n)

@[simp] theorem stateLaw_zero (M : Chain d) (μ : Distribution d) :
    stateLaw M μ 0 = μ.mass := by
  rw [stateLaw, pow_zero, vecMul_one]

theorem stateLaw_succ (M : Chain d) (μ : Distribution d) (n : ℕ) :
    stateLaw M μ (n+1) = stateLaw M μ n ᵥ* M.transition := by
  rw [stateLaw, pow_succ, ← vecMul_vecMul, stateLaw]

theorem stateLaw_nonneg (M : Chain d) (μ : Distribution d) (n : ℕ) :
    ∀ i, 0 ≤ stateLaw M μ n i := by
  induction n with
  | zero => rw [stateLaw_zero]; exact μ.nonneg
  | succ n ih =>
    intro i
    rw [stateLaw_succ, vecMul_apply_eq_sum]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (M.nonneg j i)

theorem stateLaw_total (M : Chain d) (μ : Distribution d) (n : ℕ) :
    ∑ i, stateLaw M μ n i = 1 := by
  induction n with
  | zero => rw [stateLaw_zero]; exact μ.total
  | succ n ih =>
    simp only [stateLaw_succ, vecMul_apply_eq_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, M.row_sum, mul_one, ih]

/-- Expected instantaneous reward at a specified time. -/
def expected (M : Chain d) (μ : Distribution d) (r : Vec d) (n : ℕ) : ℚ :=
  stateLaw M μ n ⬝ᵥ r

/-- Subtract the threshold from each reward. -/
def centered (r : Vec d) (τ : ℚ) : Vec d := r - fun _ => τ

theorem observed_centered (M : Chain d) (μ : Distribution d) (r : Vec d) (τ : ℚ) (n : ℕ) :
    observed M.transition (centered r τ) μ.mass n = expected M μ r n - τ := by
  rw [observed, dotProduct_mulVec, centered, dotProduct_sub]
  change expected M μ r n - (∑ i, stateLaw M μ n i * τ) = _
  rw [← Finset.sum_mul, stateLaw_total, one_mul]

/-- A recurrence of order d suffices for the threshold gap, in every dimension. -/
theorem reward_seq (M : Chain d) (μ : Distribution d) (r : Vec d) (τ : ℚ) :
    (input M.transition (centered r τ) μ.mass).seq = fun n => expected M μ r n - τ := by
  rw [input_seq]
  exact funext (observed_centered M μ r τ)

theorem reward_iff_bounded (M : Chain d) (μ : Distribution d) (r : Vec d)
    (τ : ℚ) (hd : d ≤ 4) :
    (∀ n, τ ≤ expected M μ r n) ↔
      ∀ n < horizon M.transition (centered r τ) μ.mass, τ ≤ expected M μ r n := by
  simpa only [observed_centered, sub_nonneg] using
    safe_iff_bounded M.transition (centered r τ) μ.mass hd

/-- Exact reference test for the expected-reward lower bound at every time. -/
def decideReward (M : Chain d) (μ : Distribution d) (r : Vec d) (τ : ℚ) (hd : d ≤ 4) :
    Bool := decideSafe M.transition (centered r τ) μ.mass hd

theorem decideReward_spec (M : Chain d) (μ : Distribution d) (r : Vec d)
    (τ : ℚ) (hd : d ≤ 4) :
    decideReward M μ r τ hd = true ↔ ∀ n, τ ≤ expected M μ r n := by
  simpa only [decideReward, observed_centered, sub_nonneg] using
    decideSafe_spec M.transition (centered r τ) μ.mass hd

/-- A supplied invariant representation of the centered reward gives
a reduced sequence for a chain with any number of states. -/
theorem reduced_reward_seq (M : Chain d) (μ : Distribution d) (r : Vec d) (τ : ℚ)
    {P : Mat d k} {B : Mat k k} {b : Vec k}
    (hP : M.transition * P = P * B) (hr : centered r τ = P *ᵥ b) :
    (input B b (μ.mass ᵥ* P)).seq = fun n => expected M μ r n - τ := by
  rw [invariant_seq μ.mass hP hr]
  exact funext (observed_centered M μ r τ)

theorem reduced_reward_iff_bounded (M : Chain d) (μ : Distribution d) (r : Vec d) (τ : ℚ)
    {P : Mat d k} {B : Mat k k} {b : Vec k}
    (hP : M.transition * P = P * B) (hr : centered r τ = P *ᵥ b) (hk : k ≤ 4) :
    (∀ n, τ ≤ expected M μ r n) ↔
      ∀ n < horizon B b (μ.mass ᵥ* P), τ ≤ expected M μ r n := by
  have h := reduced_reward_seq M μ r τ hP hr
  rw [input_seq] at h
  simpa only [h, sub_nonneg] using safe_iff_bounded B b (μ.mass ᵥ* P) hk

theorem reduced_decideReward_spec (M : Chain d) (μ : Distribution d) (r : Vec d) (τ : ℚ)
    {P : Mat d k} {B : Mat k k} {b : Vec k}
    (hP : M.transition * P = P * B) (hr : centered r τ = P *ᵥ b) (hk : k ≤ 4) :
    decideSafe B b (μ.mass ᵥ* P) hk = true ↔ ∀ n, τ ≤ expected M μ r n := by
  have h := reduced_reward_seq M μ r τ hP hr
  rw [input_seq] at h
  simpa only [h, sub_nonneg] using decideSafe_spec B b (μ.mass ᵥ* P) hk

/-- A finite Markov decision process with a rational immediate reward
for each state and action. -/
structure Process (d a : ℕ) where
  next : Fin d → Fin a → Distribution d
  reward : Fin d → Fin a → ℚ

/-- A fixed action distribution for each current state. -/
abbrev Policy (d a : ℕ) := Fin d → Distribution a

def deterministic (π : Fin d → Fin a) : Policy d a := fun i => point (π i)

/-- Average transition probabilities under a stationary policy. -/
def fixedChain (M : Process d a) (π : Policy d a) : Chain d where
  transition := Matrix.of fun i j => ∑ u, (π i).mass u * (M.next i u).mass j
  nonneg := by
    intro i j
    rw [Matrix.of_apply]
    exact Finset.sum_nonneg fun u _ =>
      mul_nonneg ((π i).nonneg u) ((M.next i u).nonneg j)
  row_sum := by
    intro i
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Distribution.total, mul_one]

def fixedReward (M : Process d a) (π : Policy d a) : Vec d :=
  fun i => (π i).mass ⬝ᵥ M.reward i

theorem deterministic_transition (M : Process d a) (π : Fin d → Fin a) (i j : Fin d) :
    (fixedChain M (deterministic π)).transition i j = (M.next i (π i)).mass j := by
  simp [fixedChain, deterministic, point]

theorem deterministic_reward (M : Process d a) (π : Fin d → Fin a) (i : Fin d) :
    fixedReward M (deterministic π) i = M.reward i (π i) := by
  simp [fixedReward, dotProduct, deterministic, point]

/-- Expected reward at the specified time under this one fixed policy. -/
def policyExpected (M : Process d a) (π : Policy d a) (μ : Distribution d) (n : ℕ) : ℚ :=
  ∑ i, stateLaw (fixedChain M π) μ n i * ∑ u, (π i).mass u * M.reward i u

def decidePolicy (M : Process d a) (π : Policy d a) (μ : Distribution d)
    (τ : ℚ) (hd : d ≤ 4) : Bool :=
  decideReward (fixedChain M π) μ (fixedReward M π) τ hd

theorem decidePolicy_spec (M : Process d a) (π : Policy d a) (μ : Distribution d)
    (τ : ℚ) (hd : d ≤ 4) :
    decidePolicy M π μ τ hd = true ↔ ∀ n, τ ≤ policyExpected M π μ n :=
  decideReward_spec (fixedChain M π) μ (fixedReward M π) τ hd

theorem policy_iff_bounded (M : Process d a) (π : Policy d a) (μ : Distribution d)
    (τ : ℚ) (hd : d ≤ 4) :
    (∀ n, τ ≤ policyExpected M π μ n) ↔
      ∀ n < horizon (fixedChain M π).transition (centered (fixedReward M π) τ) μ.mass,
        τ ≤ policyExpected M π μ n :=
  reward_iff_bounded (fixedChain M π) μ (fixedReward M π) τ hd

/-- Check a candidate invariant representation of the policy reward.
An accepted certificate reduces the dimension to k. None means the
certificate failed a check and says nothing about the policy. -/
def checkPolicyReduction (M : Process d a) (π : Policy d a) (μ : Distribution d) (τ : ℚ)
    (P : Mat d k) (B : Mat k k) (b : Vec k) : Option Bool :=
  if h : k ≤ 4 ∧ (fixedChain M π).transition * P = P * B ∧
      centered (fixedReward M π) τ = P *ᵥ b then
    some (decideSafe B b (μ.mass ᵥ* P) h.1)
  else none

theorem checkPolicyReduction_spec (M : Process d a) (π : Policy d a) (μ : Distribution d)
    (τ : ℚ) (P : Mat d k) (B : Mat k k) (b : Vec k) (answer : Bool) :
    checkPolicyReduction M π μ τ P B b = some answer ↔
      k ≤ 4 ∧ (fixedChain M π).transition * P = P * B ∧
      centered (fixedReward M π) τ = P *ᵥ b ∧
      (answer = true ↔ ∀ n, τ ≤ policyExpected M π μ n) := by
  unfold checkPolicyReduction
  split
  · rename_i h
    have hs : decideSafe B b (μ.mass ᵥ* P) h.1 = true ↔ ∀ n, τ ≤ policyExpected M π μ n :=
      reduced_decideReward_spec (fixedChain M π) μ (fixedReward M π) τ h.2.1 h.2.2 h.1
    rw [Option.some.injEq]
    refine ⟨fun he => ⟨h.1, h.2.1, h.2.2, he ▸ hs⟩, fun he => ?_⟩
    exact Bool.eq_iff_iff.mpr (hs.trans he.2.2.2.symm)
  · rename_i h
    exact ⟨by simp, fun he => (h ⟨he.1, he.2.1, he.2.2.1⟩).elim⟩

/-- Lift block rewards to the original state space. -/
def partitionMatrix (f : Fin d → Fin k) : Mat d k :=
  Matrix.of fun i j => if f i = j then 1 else 0

/-- Equal one-step probabilities into each block imply intertwining. -/
theorem partition_intertwines {A : Mat d d} {B : Mat k k} (f : Fin d → Fin k)
    (h : ∀ i c, (∑ j with f j = c, A i j) = B (f i) c) :
    A * partitionMatrix f = partitionMatrix f * B := by
  ext i c
  simpa [Matrix.mul_apply, partitionMatrix, mul_ite, ite_mul, Finset.sum_filter] using h i c

theorem partition_centered (f : Fin d → Fin k) {r : Vec d} {u : Vec k}
    (hr : ∀ i, r i = u (f i)) (τ : ℚ) :
    centered r τ = partitionMatrix f *ᵥ centered u τ := by
  funext i
  simp [centered, partitionMatrix, Matrix.mulVec_apply_eq_sum, ite_mul, hr]

/-- Exact state aggregation for a fixed policy on arbitrarily many states.
Supply the block transitions and the common reward in each block. -/
theorem policy_blocks (M : Process d a) (π : Policy d a) (μ : Distribution d)
    (τ : ℚ) (f : Fin d → Fin k) (B : Mat k k) (u : Vec k)
    (ht : ∀ i c, (∑ j with f j = c, (fixedChain M π).transition i j) = B (f i) c)
    (hr : ∀ i, fixedReward M π i = u (f i)) (hk : k ≤ 4) :
    decideSafe B (centered u τ) (μ.mass ᵥ* partitionMatrix f) hk = true ↔
      ∀ n, τ ≤ policyExpected M π μ n :=
  reduced_decideReward_spec (fixedChain M π) μ (fixedReward M π) τ
    (partition_intertwines f ht) (partition_centered f hr τ) hk

end Recurrence.MatrixDynamics.Markov
