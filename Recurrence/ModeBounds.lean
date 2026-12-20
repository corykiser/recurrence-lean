import Recurrence.RawModes
import Recurrence.RootBounds
import Recurrence.EffectiveModes
import Recurrence.Effective

/-!
# Linear size estimates for arithmetic expressions

The two extra levels pay for dividing a base by the dominant one and
subtracting the ratio from one. The term 18432 is twice the square of
the maximum field degree 96.
-/
noncomputable section
namespace Recurrence.Effective
open Complexity Height

def heightBudget (d : ℕ) (x : Input) : ℕ :=
  (d + 18432 + exprHeightCoeff (d+2)) * (x.encode.length + 1)

def sizeBudget (d : ℕ) (x : Input) : ℕ := (2 + exponent 96 1) * heightBudget d x

theorem heightBudget_min (d : ℕ) (x : Input) :
    d + 18432 ≤ heightBudget d x := by
  unfold heightBudget
  exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))

theorem heightBudget_ge (d : ℕ) (x : Input) :
    exprHeightCoeff (d+2) * (x.encode.length+1) ≤ heightBudget d x :=
  Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem sizeBudget_ge (d : ℕ) (x : Input) : 2 * heightBudget d x ≤ sizeBudget d x :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem sizeBudget_step (d : ℕ) (x : Input) {D : ℕ} (hD : D ≤ 96) :
    stepExponent D (heightBudget d x) ≤ sizeBudget d x := by
  apply Nat.mul_le_mul_right
  refine le_trans ?_ (Nat.le_add_left _ _)
  unfold exponent
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _))

structure ModeBounds (x : Input) (S : Set ℂ) (d M : ℕ) : Prop where
  depth : d ≤ M
  bounds : ∀ {y : ℝ}, ExprBound x S (d+2) (y : ℂ) →
    |y| ≤ 2^M ∧ (y ≠ 0 → margin M ≤ |y|)

variable {x : Input} {S : Set ℂ} {d e M : ℕ} {z c : ℂ}

theorem modeBounds (hd : x.E.order ≤ 4) (hz : ExprBound x ∅ d z)
    (hc : ExprBound x ∅ d c) : ModeBounds x {z,c} d (sizeBudget d x) := by
  have hm := sizeBudget_ge d x
  have ht := heightBudget_min d x
  refine ⟨by omega, ?_⟩
  intro y hy
  by_cases h0 : y = 0
  · simp [h0]
  obtain ⟨K, f, nf, σ, _, _, _, _, _, lift⟩ := phase_field_height x hd hz hc
  obtain ⟨u, hu, hh⟩ := lift _ _ hy
  have hne : σ u ≠ 0 := by rw [hu]; exact_mod_cast h0
  have hb := dyadic_of_height σ u (hh.trans (Nat.cast_le.mpr (heightBudget_ge d x))) hne
  rw [hu, Complex.norm_real, Real.norm_eq_abs] at hb
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
  refine ⟨hb.1.trans hp, fun _ => (div_le_iff₀ (by positivity : (0:ℝ) < 2^sizeBudget d x)).mpr ?_⟩
  rw [mul_comm]
  exact hb.2.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg y))

namespace ModeBounds

theorem shrink (h : ModeBounds x S d M) (he : e ≤ d) : ModeBounds x S e M :=
  ⟨he.trans h.depth, fun hy => h.bounds (hy.mono (by omega))⟩

theorem small (h : ModeBounds x S d M) {y : ℝ} (hy : ExprBound x S d (y:ℂ)) :
    |y| ≤ 2^M := (h.bounds (hy.mono (by omega))).1

theorem large (h : ModeBounds x S d M) {y : ℝ} (hy : ExprBound x S d (y:ℂ))
    (h0 : y ≠ 0) : margin M ≤ |y| := (h.bounds (hy.mono (by omega))).2 h0

theorem away (h : ModeBounds x S d M) {y : ℝ} (hy : ExprBound x S (d+1) (y:ℂ))
    (hne : y ≠ 1) : margin M ≤ |y - 1| := by
  apply (h.bounds (y := y - 1) ?_).2 (sub_ne_zero.mpr hne)
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  exact hy.sub .one

theorem below (h : ModeBounds x S d M) {y : ℝ} (hy : ExprBound x S (d+1) (y:ℂ))
    (hlt : y < 1) : y ≤ 1 - 1 / 2^M := by
  have hs := h.away hy hlt.ne
  rw [abs_of_neg (sub_neg.mpr hlt), margin] at hs
  linarith

end ModeBounds
end Recurrence.Effective
