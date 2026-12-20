import Recurrence.MatrixSize
import Recurrence.MarkovEmbeddingSize
import Recurrence.LinearEquivalence
import Recurrence.LinearWindow

/-!
# Bit bounds for an expected reward at a fixed starting state

The binary size is measured on the original twenty rational numbers.
The threshold is zero, since it can be subtracted from each reward.
-/

namespace Recurrence.MatrixDynamics.Markov
open Complexity Effective

def cost (M : Chain 4) (r : Vec 4) : ℕ := dataBits M.transition r + 1

def traceInput (M : Chain 4) (r : Vec 4) : Input :=
  input M.transition r (point 0).mass

theorem trace_seq (M : Chain 4) (r : Vec 4) (n : ℕ) :
    (traceInput M r).seq n = expected M (point 0) r n := by
  rw [traceInput, input_seq, observed, Matrix.dotProduct_mulVec]
  rfl

theorem trace_size : ∃ K : ℕ, ∀ (M : Chain 4) (r : Vec 4),
    (traceInput M r).encode.length + 1 ≤ K * cost M r := by
  obtain ⟨K,hK⟩ := input_size 4
  refine ⟨K*8, fun M r => ?_⟩
  obtain ⟨hM,hr⟩ := dataBound M.transition r
  let L := dataBits M.transition r + 7
  have hp : ∀ i, Input.ratBits ((point (0:Fin 4)).mass i) ≤ L := by
    intro i
    simp only [point]
    split
    · exact le_trans (show Input.ratBits 1 ≤ 7 by rfl) (Nat.le_add_left ..)
    · exact le_trans (show Input.ratBits 0 ≤ 7 by
        change 5 ≤ 7
        decide) (Nat.le_add_left ..)
  refine (hK M.transition r _ L (fun i j => (hM i j).trans (Nat.le_add_right ..))
    (fun i => (hr i).trans (Nat.le_add_right ..)) hp).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by unfold L cost; omega)

/-- A bound for all four-state chains, with no irreducibility or
convergence assumption. -/
def RewardBound : Prop :=
  ∃ C : ℕ, ∀ (M : Chain 4) (r : Vec 4), (∃ n, expected M (point 0) r n < 0) →
    ∃ n < 2^(C * cost M r), expected M (point 0) r n < 0

/-- Restrict to doubly stochastic chains with an entrywise lower and
upper bound, and rewards of zero stationary mean. -/
def MixingBound : Prop :=
  ∃ C : ℕ, ∀ (M : Chain 4) (r : Vec 4),
    (∀ i j, 1/8 ≤ M.transition i j ∧ M.transition i j ≤ 3/8) →
    (∀ j, ∑ i, M.transition i j = 1) → (∑ i, r i) = 0 →
    (∃ n, expected M (point 0) r n < 0) →
    ∃ n < 2^(C * cost M r), expected M (point 0) r n < 0

theorem mixing_of_reward (h : RewardBound) : MixingBound := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun M r _ _ _ => hC M r⟩

theorem reward_of_four (h : LinearBound 4) : RewardBound := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨K,hK⟩ := trace_size
  refine ⟨C*K, fun M r hneg => ?_⟩
  obtain ⟨i,hi,h⟩ := hC (traceInput M r) le_rfl (by simpa only [trace_seq] using hneg)
  refine ⟨i,hi.trans_le (Nat.pow_le_pow_right (by decide) ?_), by rwa [trace_seq] at h⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hK M r)

theorem quadratic_reward : ∃ C : ℕ, ∀ (M : Chain 4) (r : Vec 4),
    (∃ n, expected M (point 0) r n < 0) →
    ∃ n < 2^(C * (cost M r)^2), expected M (point 0) r n < 0 := by
  obtain ⟨K,hK⟩ := trace_size
  refine ⟨indexConstant*K^2, fun M r hneg => ?_⟩
  obtain ⟨i,hi,h⟩ := quadraticWitness4 (traceInput M r) le_rfl
    (by simpa only [trace_seq] using hneg)
  refine ⟨i,hi.trans_le (Nat.pow_le_pow_right (by decide) ?_), by rwa [trace_seq] at h⟩
  rw [Nat.mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hK M r) _)

theorem stabilize_reward : ∃ C : ℕ, ∀ (M : Chain 4) (r : Vec 4),
    (∃ N, ∀ n ≥ N, 0 ≤ expected M (point 0) r n) →
    ∀ n ≥ 2^(C * cost M r), 0 ≤ expected M (point 0) r n := by
  obtain ⟨K,hK⟩ := trace_size
  refine ⟨linearWindowConstant*K, fun M r hpos n hn => ?_⟩
  rw [← trace_seq]
  apply linearStabilization4 (traceInput M r) le_rfl (by simpa only [trace_seq] using hpos)
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hn
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hK M r)

end Recurrence.MatrixDynamics.Markov
