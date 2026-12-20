import Recurrence.CosineInput
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Minimal order of the rational cosine samples

The phase cancels out of the three by three Hankel determinant. After
passing to any arithmetic progression with positive stride, a rotation
of infinite order still has nonzero imaginary part. The determinant is
therefore strictly negative. This rules out recurrences of order below
three on every such progression, including all tails.
-/
namespace Recurrence.CosineBarrier
open scoped ComplexConjugate

noncomputable def hankel (s : ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => s (i.val+j.val)

private noncomputable def det5 (x y z u v : ℝ) :=
  x*z*v - x*u*u - y*y*v + y*u*z + z*y*u - z*z*z

private theorem det_eq (s : ℕ → ℝ) :
    (hankel s).det = det5 (s 0) (s 1) (s 2) (s 3) (s 4) :=
  Matrix.det_fin_three _

private theorem det5_wave (t a x y : ℝ) :
    let z := 2*a*y-x
    let u := 2*a*z-y
    let v := 2*a*u-z
    det5 (t-x) (t-y) (t-z) (t-u) (t-v) = -4*t*(1-a)^2*(x^2-2*a*x*y+y^2) := by
  unfold det5
  ring

private theorem amplitude {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    w.re^2 - 2*z.re*w.re*(w*z).re + (w*z).re^2 = z.im^2 := by
  have h₁ := Complex.sq_norm_sub_sq_re z
  have h₂ := Complex.sq_norm_sub_sq_re w
  rw [hz,one_pow] at h₁
  rw [hw,one_pow] at h₂
  rw [Complex.mul_re]
  calc
    _ = w.re^2*(1-z.re^2) + w.im^2*z.im^2 := by ring
    _ = _ := by rw [h₁,← h₂]; ring

/-- The determinant for a unit oscillation plus a constant is independent
of the phase. The formula also covers real and periodic rotations. -/
theorem wave_hankel {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) (t : ℝ) :
    (hankel (fun n => t - (w*z^n).re)).det = -4*t*(1-z.re)^2*z.im^2 := by
  rw [det_eq]
  have h₂ := wave_pair w hz 0
  have h₃ := wave_pair w hz 1
  have h₄ := wave_pair w hz 2
  norm_num only [Nat.reduceAdd] at h₂ h₃ h₄
  simp only [h₄,h₃,h₂,pow_zero,pow_one,mul_one]
  exact (det5_wave t z.re w.re (w*z).re).trans (by rw [amplitude hw hz])

variable {z : ℂ} {a : ℚ} {q : ℕ}

theorem sample_hankel (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q) (r m : ℕ) :
    (hankel (fun n => ((sample a q).seq (r+m*n) : ℝ))).det =
      -4*(threshold a q : ℝ)*(1-(z^m).re)^2*(z^m).im^2 := by
  have hw : ‖phase z a q * z^r‖ = 1 := by
    rw [norm_mul,phase_unit hz ha hq,norm_pow,hz,one_pow,one_mul]
  have hstep : ‖z^m‖ = 1 := by rw [norm_pow,hz,one_pow]
  simp only [sample_seq hz ha, pow_add, pow_mul, ← mul_assoc]
  exact wave_hankel hw hstep _

private theorem threshold_pos (a : ℚ) (hq : 0 < q) : 0 < (threshold a q : ℝ) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold threshold d
  push_cast
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a:ℝ)]

theorem sample_hankel_neg (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    (hnt : ∀ k : ℕ, 0 < k → z^k ≠ 1) (r m : ℕ) (hm : 0 < m) :
    (hankel (fun n => ((sample a q).seq (r+m*n) : ℝ))).det < 0 := by
  have hv : ‖z^m‖ = 1 := by rw [norm_pow,hz,one_pow]
  have hi : (z^m).im ≠ 0 := by
    intro he
    have hc := Complex.conj_eq_iff_im.mpr he
    apply hnt (m+m) (by omega)
    rw [pow_add,← hc]
    conv_lhs => lhs; rw [hc]
    rw [Complex.mul_conj, ← Complex.sq_norm, hv, one_pow, Complex.ofReal_one]
  have hr : 1-(z^m).re ≠ 0 := by
    intro he
    have hs := Complex.sq_norm_sub_sq_re (z^m)
    rw [hv,← sub_eq_zero.mp he,one_pow,sub_self] at hs
    exact (sq_pos_of_ne_zero hi).ne hs
  have ht := threshold_pos a hq
  rw [sample_hankel hz ha hq,neg_mul,neg_mul,neg_mul]
  exact neg_lt_zero.mpr (by positivity)

theorem sample_infinitely_many_negatives (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re)
    (hq : 0 < q) (hnt : ∀ k : ℕ, 0 < k → z^k ≠ 1) :
    {n | (sample a q).seq n < 0}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n,hn,hneg⟩ := sample_late hz ha hq hnt (N+1)
  exact ⟨n,hneg,hn⟩

/-- Every sequence satisfying a linear recurrence of order below three
has singular leading three by three Hankel matrix. -/
theorem order_of_hankel {s : ℕ → ℝ} {E : LinearRecurrence ℝ}
    (hs : E.IsSolution s) (hd : (hankel s).det ≠ 0) : 3 ≤ E.order := by
  rcases E with ⟨k,c⟩
  change 3 ≤ k
  change ∀ n, s (n+k) = ∑ i : Fin k, c i * s (n+i.val) at hs
  by_contra! hk
  have h₂ : ∃ u v : ℝ, ∀ n : ℕ, s (n+2) = u*s n + v*s (n+1) := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact ⟨0,0,fun n => by simpa using hs (n+2)⟩
    · exact ⟨0,c 0,fun n => by simpa using hs (n+1)⟩
    · exact ⟨c 0,c 1,fun n => by simpa [Fin.sum_univ_two] using hs n⟩
  obtain ⟨u,v,h⟩ := h₂
  apply hd
  rw [det_eq]
  have h₄ := h 2
  have h₃ := h 1
  have h₀ := h 0
  norm_num only [Nat.reduceAdd] at h₄ h₃ h₀
  rw [h₄,h₃,h₀]
  unfold det5
  ring

/-- This lower bound also applies when the recurrence has real
coefficients, and after any positive stride or shift. -/
theorem sample_stride_minimal (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    (hnt : ∀ k : ℕ, 0 < k → z^k ≠ 1) (r m : ℕ) (hm : 0 < m)
    {E : LinearRecurrence ℝ}
    (h : E.IsSolution (fun n => ((sample a q).seq (r+m*n) : ℝ))) :
    3 ≤ E.order :=
  order_of_hankel h (sample_hankel_neg hz ha hq hnt r m hm).ne

/-- The supplied rational order-three recurrence has minimal order. -/
theorem sample_minimal (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    (hnt : ∀ k : ℕ, 0 < k → z^k ≠ 1)
    {E : LinearRecurrence ℚ} (h : E.IsSolution (sample a q).seq) :
    (sample a q).E.order ≤ E.order := by
  let F : LinearRecurrence ℝ := ⟨E.order,fun i => (E.coeffs i : ℝ)⟩
  refine sample_stride_minimal hz ha hq hnt 0 1 (by decide) (E := F) ?_
  intro n
  have he := congrArg (fun x : ℚ => (x : ℝ)) (h n)
  simpa [F] using he

end Recurrence.CosineBarrier
