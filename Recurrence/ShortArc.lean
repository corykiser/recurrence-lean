import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Recurrence.Bisect

/-!
# Eliminating a rotating term on a short arithmetic progression

Indices here run from 0 through L inclusive, so there are L edges.
The cosine comparison is reduced to a three-term expression in the
real amplitudes and a bisection on a discrete Wronskian. The zero case
is included in both monotonicity directions.
-/
noncomputable section

namespace Recurrence.ShortArc
open Real

/-- The homogeneous second-order operator for a rotation by δ radians. -/
def Q (δ : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  f (i+2) - 2 * cos δ * f (i+1) + f i

def wave (θ δ : ℝ) (i : ℕ) := cos (θ - i * δ)

/-- The sum of the two solutions based at the endpoints. -/
def weight (L : ℕ) (δ : ℝ) (i : ℕ) :=
  wave 0 δ i + wave (L * δ) δ i

def wronskian (g f : ℕ → ℝ) (i : ℕ) :=
  g i * f (i+1) - g (i+1) * f i

def gap (a d : ℕ → ℝ) (θ δ : ℝ) (i : ℕ) :=
  a i / d i - wave θ δ i

def numerator (a d : ℕ → ℝ) (δ : ℝ) (i : ℕ) :=
  a (i+2) * d (i+1) * d i - 2 * cos δ * a (i+1) * d (i+2) * d i +
    a i * d (i+1) * d (i+2)

theorem wave_annihilated (θ δ : ℝ) (i : ℕ) : Q δ (wave θ δ) i = 0 := by
  let x : ℝ := θ - ((i+1 : ℕ) : ℝ) * δ
  have h₁ : θ - ((i+2 : ℕ) : ℝ) * δ = x - δ := by dsimp [x]; push_cast; ring
  have h₂ : θ - i * δ = x + δ := by dsimp [x]; push_cast; ring
  unfold Q wave
  rw [h₁, h₂, cos_sub, cos_add]
  dsimp [x]
  ring

theorem weight_annihilated (L : ℕ) (δ : ℝ) (i : ℕ) : Q δ (weight L δ) i = 0 := by
  have e₁ := wave_annihilated 0 δ i
  have e₂ := wave_annihilated (L * δ) δ i
  unfold Q at *
  unfold weight
  linarith

theorem weight_pos {L i : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hs : L * δ < π) (hi : i ≤ L) :
    0 < weight L δ i := by
  have il : (i : ℝ) * δ ≤ L * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd
  have iz : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hd
  unfold weight wave
  rw [zero_sub, cos_neg, cos_add_cos]
  exact mul_pos (mul_pos (by norm_num)
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem clear_denominators (a d : ℕ → ℝ) (θ δ : ℝ) (i : ℕ)
    (h₀ : 0 < d i) (h₁ : 0 < d (i+1)) (h₂ : 0 < d (i+2)) :
    Q δ (gap a d θ δ) i = numerator a d δ i / (d i * d (i+1) * d (i+2)) := by
  have hc := wave_annihilated θ δ i
  unfold Q at *
  unfold gap numerator
  rw [show wave θ δ (i+2) = 2 * cos δ * wave θ δ (i+1) - wave θ δ i by linarith]
  field_simp
  ring

theorem wronskian_step (L : ℕ) (δ : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    wronskian (weight L δ) f (i+1) - wronskian (weight L δ) f i =
      weight L δ (i+1) * Q δ f i := by
  have hw := weight_annihilated L δ i
  unfold Q at *
  unfold wronskian
  rw [show weight L δ (i+2) = 2 * cos δ * weight L δ (i+1) - weight L δ i by linarith]
  ring

theorem quotient_step {g : ℕ → ℝ} (f : ℕ → ℝ) (i : ℕ)
    (h : 0 < g i) (h' : 0 < g (i+1)) :
    f (i+1) / g (i+1) - f i / g i = wronskian g f i / (g i * g (i+1)) := by
  unfold wronskian
  field_simp

/-- The entire trigonometric term has disappeared from the sign test on the right. -/
theorem two_stage_identity {L : ℕ} {a d : ℕ → ℝ} {δ : ℝ} (θ : ℝ)
    (hd : 0 ≤ δ) (hs : L * δ < π) (hp : ∀ j ≤ L, 0 < d j) (i : ℕ) (hi : i + 2 ≤ L) :
    ∃ t : ℝ, 0 < t ∧
      wronskian (weight L δ) (gap a d θ δ) (i+1) -
        wronskian (weight L δ) (gap a d θ δ) i = t * numerator a d δ i := by
  have d₀ := hp i (by omega)
  have d₁ := hp (i+1) (by omega)
  have d₂ := hp (i+2) hi
  refine ⟨weight L δ (i+1) / (d i * d (i+1) * d (i+2)),
    div_pos (weight_pos hd hs (by omega)) (mul_pos (mul_pos d₀ d₁) d₂), ?_⟩
  rw [wronskian_step, clear_denominators a d θ δ i d₀ d₁ d₂]
  ring

end Recurrence.ShortArc
