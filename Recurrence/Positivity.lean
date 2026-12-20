import Recurrence.FromRecurrence
import Recurrence.Periodic

/-!
# Combining the two parity cutoffs

This file states the precise conditional infinite-horizon result. A bound
is justified by a quantitative separation estimate, or by a point from
which the negative predicate repeats. Nothing assumes that the supplied
bound captures a negative witness.
-/
noncomputable section
namespace Recurrence.FromRecurrence
open RealModes

/-- Inputs to the infinite-horizon argument. -/
inductive Certified (m : Model) : ℕ → Prop where
  | analytic (M : ℕ) (hb : m.b = 1) (h : Tail.TailData (evaluate m.a) m.α m.β M) :
      Certified m (Tail.horizon M)
  | repeating (N p : ℕ) (hp : 0 < p)
      (hs : ∀ i, N ≤ i → (m.eval (i+p) < 0 ↔ m.eval i < 0)) : Certified m (N+p)

theorem Certified.cutoff {m : Model} {K : ℕ} (h : Certified m K) :
    (∃ i, m.eval i < 0) ↔ ∃ i < K, m.eval i < 0 := by
  cases h with
  | analytic M hb ht =>
    have he (i : ℕ) : m.eval i = Tail.value (evaluate m.a) m.α m.β i := by
      rw [Model.eval, hb, one_mul]
      rfl
    simpa only [he] using Tail.normalized_cutoff ht
  | repeating N p hp hs => exact Periodic.stable_cutoff hp hs

/-- Existence for a real-only signal. No effective bound on N is asserted. -/
theorem certified_real (m : Model) (hb : m.b = 0) : ∃ K, Certified m K := by
  obtain ⟨N,h,_⟩ := Periodic.real_modes_cutoff m.a
  refine ⟨N+1, .repeating N 1 (by decide) ?_⟩
  have same : ∀ x y : ℝ, tag x = tag y → (x < 0 ↔ y < 0) := by
    intro x y hxy
    have tag_neg : ∀ z : ℝ, tag z = -1 ↔ z < 0 := by
      intro z
      by_cases hz : z < 0
      · simp [tag, hz, not_lt.mpr hz.le]
      · unfold tag
        split_ifs <;> simp_all
    rw [← tag_neg, ← tag_neg, hxy]
  intro i hi
  simp only [Model.eval, hb, zero_mul, sub_zero]
  exact same _ _ ((h (i+1) (by omega)).trans (h i hi).symm)

/-- A periodic phase also yields a certificate, with existential starting point. -/
theorem certified_periodic (m : Model) {p : ℕ} {z : ℤ}
    (hp : 0 < p) (hz : (p:ℝ)*m.α = z) : ∃ K, Certified m K := by
  obtain ⟨N,h,_⟩ := Periodic.torsion_cutoff m.a (constant m.b) m.β hp hz
  refine ⟨N+p,.repeating N p hp ?_⟩
  simpa only [Periodic.modulated, constant_eval, Model.eval] using h

/-- The prefix of length d is read directly. The two tails have separate budgets. -/
def horizon (d K₀ K₁ : ℕ) : ℕ := d + 2 * max K₀ K₁

theorem combine_cutoffs {u : ℕ → ℚ} {d K₀ K₁ : ℕ} {e o : Model}
    (hr : Represents u d e o) (he : Certified e K₀) (ho : Certified o K₁) :
    (∃ i, u i < 0) ↔ ∃ i < horizon d K₀ K₁, u i < 0 := by
  refine ⟨?_,fun ⟨i,_,hi⟩ => ⟨i,hi⟩⟩
  rintro ⟨i,hi⟩
  unfold horizon
  by_cases hp : i < d
  · exact ⟨i,by omega,hi⟩
  let k := (i-d)/2
  have hk : i = 2*k+d ∨ i = 2*k+1+d := by dsimp [k]; omega
  rcases hk with ha|ha
  · obtain ⟨j,hj,h⟩ := he.cutoff.mp ⟨k, (hr.even_sign k).mp (ha ▸ hi)⟩
    exact ⟨2*j+d,by omega,(hr.even_sign j).mpr h⟩
  · obtain ⟨j,hj,h⟩ := ho.cutoff.mp ⟨k, (hr.odd_sign k).mp (ha ▸ hi)⟩
    exact ⟨2*j+1+d,by omega,(hr.odd_sign j).mpr h⟩

/-- The central infinite-horizon conclusion, conditional on the arithmetic data. -/
theorem certified_first {u : ℕ → ℚ} {d K₀ K₁ : ℕ} {e o : Model}
    (hr : Represents u d e o) (he : Certified e K₀) (ho : Certified o K₁) :
    match search u d e o (horizon d K₀ K₁) with
    | none => ∀ i, 0 ≤ u i
    | some i => i < horizon d K₀ K₁ ∧ u i < 0 ∧ ∀ j < i, 0 ≤ u j := by
  have hf := search_spec hr (horizon d K₀ K₁)
  cases eq : search u d e o (horizon d K₀ K₁) with
  | some i =>
    rw [eq] at hf
    exact hf
  | none =>
    rw [eq] at hf
    intro i
    by_contra! hi
    obtain ⟨j,hj,hneg⟩ := (combine_cutoffs hr he ho).mp ⟨i,hi⟩
    exact (hf j hj).not_gt hneg

theorem positivity_iff {u : ℕ → ℚ} {d K₀ K₁ : ℕ} {e o : Model}
    (hr : Represents u d e o) (he : Certified e K₀) (ho : Certified o K₁) :
    (∀ i, 0 ≤ u i) ↔ search u d e o (horizon d K₀ K₁) = none := by
  have hf := certified_first hr he ho
  cases eq : search u d e o (horizon d K₀ K₁) with
  | none =>
    rw [eq] at hf
    exact ⟨fun _ => rfl,fun _ => hf⟩
  | some i =>
    rw [eq] at hf
    exact ⟨fun h => ((h i).not_gt hf.2.1).elim, by simp⟩

end Recurrence.FromRecurrence
