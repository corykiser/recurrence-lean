import Recurrence.CosineInput
import Recurrence.CosinePolynomial
import Recurrence.MatchedModels
import Recurrence.SeparatedWindow

/-!
# The linear witness problem in orders three and four

All implications are unconditional. The equivalence does not assert
that either side holds. Only the arithmetic hypothesis on the right
mentions rotations, heights or powers.
-/

namespace Recurrence.Effective

open Complexity OrderFour CosineBarrier

/-- There is a uniform linear upper bound on the bits of a negative
index whenever at least one negative term exists. -/
def LinearBound (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ x : Input, x.E.order ≤ d → (∃ i, x.seq i < 0) →
    ∃ i < 2^(C*(x.encode.length+1)), x.seq i < 0

/-- All positive powers of the three roots are pairwise distinct. -/
def SimpleBound3 : Prop :=
  ∃ C : ℕ, ∀ x : Input, x.E.order = 3 →
    (∀ k : ℕ, 0 < k →
      (((x.E.charPoly.map (algebraMap ℚ ℂ)).roots.map fun w => w^k)).Nodup) →
    (∃ i, x.seq i < 0) → ∃ i < 2^(C*(x.encode.length+1)), x.seq i < 0

/-- The test family uses only a rational cosine and one positive integer.
A member always has negative terms, even arbitrarily far out. -/
def SampleBound : Prop :=
  ∃ C : ℕ, ∀ {z : ℂ} {a : ℚ} {q : ℕ}, ‖z‖ = 1 → (a : ℝ) = z.re → 0 < q →
    (∀ k : ℕ, 0 < k → z^k ≠ 1) →
    ∃ i < 2^(C*((sample a q).encode.length+1)), (sample a q).seq i < 0

theorem LinearBound.mono {m n : ℕ} (h : LinearBound n) (hle : m ≤ n) : LinearBound m := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x hd => hC x (hd.trans hle)⟩

theorem simple_of_three (h : LinearBound 3) : SimpleBound3 := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x hd _ => hC x hd.le⟩

theorem samples_of_simple (h : SimpleBound3) : SampleBound := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro z a q hz ha hq hnt
  exact hC (sample a q) rfl (sample_roots_powers hz ha q hnt) (sample_hits hz ha hq hnt)

/-- A single short negative index would certify a lower bound on the
distance of the q-th power from one. -/
theorem gap_of_samples (h : SampleBound) : AdditiveGap := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C*1024+7,?_⟩
  intro z a q hz ha hq hnt
  obtain ⟨n,hn,hn'⟩ := hC hz ha hq hnt
  have hm := sample_obstruction hz ha hq n hn'
  have hsize := sample_size a q
  have hscale : (n:ℝ) ≤ 2^(C*((sample a q).encode.length+1)) := by exact_mod_cast hn.le
  have hc : 4 * Input.ratBits a + (3 + C*((sample a q).encode.length+1)) ≤
      (C*1024+7) * paramBits a q := by
    have h' := Nat.mul_le_mul_left C hsize
    rw [← Nat.mul_assoc] at h'
    rw [Nat.add_mul]
    unfold paramBits at *
    omega
  have he : (2:ℝ)^(4 * Input.ratBits a) * (8 * (n:ℝ)) ≤
      2^((C*1024+7)*paramBits a q) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
    rw [pow_add, pow_add, show (2 : ℝ)^3 = 8 by norm_num]
    gcongr
  calc
    1 ≤ (2:ℝ)^(4*Input.ratBits a) * |z.im| := im_lower hz ha hnt
    _ ≤ (2:ℝ)^(4*Input.ratBits a) * (8*n*‖z^q-1‖) :=
      mul_le_mul_of_nonneg_left hm.le (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem matched_of_gap (h : AdditiveGap) : ∃ C, MatchedRootSeparation4 C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C*33,?_⟩
  intro x hd _ z hz hi hnt r hr he q hq
  obtain ⟨hu,a,ha,hbit⟩ := phase_coordinate hd hz hi hnt hr he
  refine (hC hu ha hq hnt).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left C (by unfold paramBits; omega)

theorem four_of_gap (h : AdditiveGap) : LinearBound 4 := by
  obtain ⟨C,hC⟩ := matched_of_gap h
  exact linearWitness4_of_matched matchedModels4 hC

theorem linear_four_iff_additive : LinearBound 4 ↔ AdditiveGap :=
  ⟨fun h => gap_of_samples (samples_of_simple (simple_of_three (h.mono (by decide)))), four_of_gap⟩

theorem linear_four_iff_samples : LinearBound 4 ↔ SampleBound :=
  ⟨fun h => samples_of_simple (simple_of_three (h.mono (by decide))),
    fun h => four_of_gap (gap_of_samples h)⟩

theorem linear_four_iff_simple_three : LinearBound 4 ↔ SimpleBound3 :=
  ⟨fun h => simple_of_three (h.mono (by decide)),
    fun h => linear_four_iff_samples.mpr (samples_of_simple h)⟩

theorem linear_four_iff_three : LinearBound 4 ↔ LinearBound 3 :=
  ⟨fun h => h.mono (by decide), fun h => linear_four_iff_simple_three.mpr (simple_of_three h)⟩

/-- An equivalence of uniform bounds. Neither side is a hypothesis of this theorem. -/
theorem linear_four_iff_polynomial : LinearBound 4 ↔ PolynomialGap :=
  linear_four_iff_additive.trans additive_iff_polynomial

theorem linear_three_iff_polynomial : LinearBound 3 ↔ PolynomialGap :=
  linear_four_iff_three.symm.trans linear_four_iff_polynomial

end Recurrence.Effective
