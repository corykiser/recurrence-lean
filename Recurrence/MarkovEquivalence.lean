import Recurrence.MarkovBounds
import Recurrence.MarkovEncoding

/-!
# A four-state version of the uniform witness question

The converse uses only a fixed initial state, doubly stochastic transition
matrices bounded away from zero and rewards of exactly zero uniform mean.
The expected reward is tested at a single time, with no accumulation.
-/

namespace Recurrence.MatrixDynamics.Markov

open Effective CosineBarrier Complexity

theorem reward_sum (a : ℚ) (q : ℕ) : ∑ i, reward a q i = 0 := by
  simp [reward, lift, Fin.sum_univ_succ]

theorem embedding_negative (a : ℚ) (q : ℕ) (ha : -1 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    expected (embedding a ha ha') (point 0) (reward a q) n < 0 ↔ (sample a q).seq n < 0 := by
  rw [embedding_expected]
  have h : (0:ℚ) < (1/64)^n := by positivity
  exact ⟨fun hn => lt_of_not_ge (fun hge => hn.not_ge (mul_nonneg h.le hge)),
    fun hn => mul_neg_of_pos_of_neg h hn⟩

theorem gap_of_mixing (h : MixingBound) : AdditiveGap := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C*163841+7,?_⟩
  intro z a q hz ha hq hnt
  have hab : |(a:ℝ)| ≤ 1 := by rw [ha, ← hz]; exact Complex.abs_re_le_norm z
  have hlo : -1 ≤ a := by exact_mod_cast (abs_le.mp hab).1
  have hhi : a ≤ 1 := by exact_mod_cast (abs_le.mp hab).2
  let M := embedding a hlo hhi
  obtain ⟨k,hk⟩ := sample_hits hz ha hq hnt
  obtain ⟨n,hn,hneg⟩ := hC M (reward a q) (entry_bounds a hlo hhi) (column_sum a)
    (reward_sum a q) ⟨k,(embedding_negative a q hlo hhi k).mpr hk⟩
  have hm := sample_obstruction hz ha hq n ((embedding_negative a q hlo hhi n).mp hneg)
  have hsize : cost M (reward a q) ≤ 163841 * paramBits a q := by
    change dataBits (transition a) _ + 1 ≤ _
    have hb := embedding_size a q
    unfold paramBits at *
    omega
  have hn' : (n:ℝ) ≤ 2^(C * cost M (reward a q)) := by exact_mod_cast hn.le
  have hc : 4 * Input.ratBits a + (3 + C * cost M (reward a q)) ≤
      (C*163841+7) * paramBits a q := by
    have h' := Nat.mul_le_mul_left C hsize
    rw [← Nat.mul_assoc] at h'
    rw [Nat.add_mul]
    unfold paramBits at *
    omega
  have he : (2:ℝ)^(4*Input.ratBits a) * (8*n) ≤ 2^((C*163841+7) * paramBits a q) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
    rw [pow_add, pow_add, show (2 : ℝ)^3 = 8 by norm_num]
    gcongr
  calc
    1 ≤ (2:ℝ)^(4*Input.ratBits a) * |z.im| := im_lower hz ha hnt
    _ ≤ (2:ℝ)^(4*Input.ratBits a) * (8*n*‖z^q-1‖) :=
      mul_le_mul_of_nonneg_left hm.le (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem four_iff_mixing : LinearBound 4 ↔ MixingBound :=
  ⟨fun h => mixing_of_reward (reward_of_four h), fun h => four_of_gap (gap_of_mixing h)⟩

theorem four_iff_reward : LinearBound 4 ↔ RewardBound :=
  ⟨reward_of_four,fun h => four_iff_mixing.mpr (mixing_of_reward h)⟩

theorem mixing_iff_polynomial : MixingBound ↔ PolynomialGap :=
  four_iff_mixing.symm.trans linear_four_iff_polynomial

end Recurrence.MatrixDynamics.Markov
