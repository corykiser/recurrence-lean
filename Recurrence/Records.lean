import Recurrence.Compression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Which rotation samples can witness a sign failure?

For an increasing threshold it suffices to test the two lists of strict
records. Reversing a decreasing interval is valid for existence only.
-/
noncomputable section
namespace Recurrence.Records
open Real Compression

/-- A weak query also regards exact equality as a hit. -/
def Hit (weak : Bool) (x : ℝ) : Prop := if weak then x ≤ 0 else x < 0

theorem Hit.down {weak : Bool} {x y : ℝ} (hy : Hit weak y) (h : x ≤ y) : Hit weak x := by
  cases weak
  · exact lt_of_le_of_lt h hy
  · exact le_trans h hy

theorem Hit.div {weak : Bool} {x y : ℝ} (hy : 0 < y) : Hit weak (x/y) ↔ Hit weak x := by
  cases weak <;> simp only [Hit, Bool.false_eq_true, ite_false, ite_true,
    div_lt_iff₀ hy, div_le_iff₀ hy, zero_mul]

def phase (α β : ℝ) (k : ℕ) := cos ((β - k * α) * (2 * π))

theorem phase_mod (α β : ℝ) (k : ℕ) :
    phase α β k = cos (residual α β k * (2 * π)) := by
  unfold Compression.residual Int.fract phase
  rw [sub_mul (β - k * α), cos_sub_int_mul_two_pi]

theorem phase_neg (α β : ℝ) (k : ℕ) : phase (-α) (-β) k = phase α β k := by
  unfold phase
  rw [show (-β - k * -α) * (2 * π) = -((β - k * α) * (2 * π)) by ring, cos_neg]

theorem near_side (α β : ℝ) (k : ℕ) :
    residual α β k ≤ 1/2 ∨ residual (-α) (-β) k ≤ 1/2 := by
  by_cases h : residual α β k ≤ 1/2
  · exact .inl h
  right
  have hn : Int.fract (β - k * α) ≠ 0 := ne_of_gt (by change 0 < residual α β k; linarith)
  unfold Compression.residual at *
  rw [show -β - k * -α = -(β - k * α) by ring, Int.fract_neg hn]
  linarith

variable {T : ℕ → ℝ} {α β : ℝ} {H k : ℕ} {weak : Bool}

theorem first_on_side (hm : ∀ i < k, T i ≤ T k)
    (hk : Hit weak (T k - phase α β k))
    (prev : ∀ i < k, ¬Hit weak (T i - phase α β i))
    (near : residual α β k ≤ 1/2) : IsRecord α β k := by
  intro i hi
  by_contra! h
  have he : phase α β k ≤ phase α β i := by
    rw [phase_mod, phase_mod]
    apply cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (residual_nonneg _ _ _) (by positivity)
    · nlinarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_right h (by positivity)
  exact prev i hi (hk.down (sub_le_sub (hm i hi) he))

/-- A first hit cannot be hidden behind a tie in distance. -/
theorem first_record (hm : ∀ i < k, T i ≤ T k)
    (hk : Hit weak (T k - phase α β k))
    (prev : ∀ i < k, ¬Hit weak (T i - phase α β i)) :
    IsRecord α β k ∨ IsRecord (-α) (-β) k := by
  rcases near_side α β k with h | h
  · exact .inl (first_on_side hm hk prev h)
  · right
    exact first_on_side (weak := weak) hm (by simpa only [phase_neg] using hk)
      (by simpa only [phase_neg] using prev) h

/-- Two logarithmic lists, one per orientation, suffice on the whole block. -/
theorem compressed_hits (α β : ℝ) (T : ℕ → ℝ) (weak : Bool) {H : ℕ}
    (hH : 0 < H) (mono : ∀ i j, i < j → j < H → T i ≤ T j) :
    ∃ rs ss : List Run, rs.length + ss.length ≤ 2 * (Nat.log 2 H + 2) ∧
      (∀ r ∈ rs, r.valid α β H) ∧ (∀ r ∈ ss, r.valid (-α) (-β) H) ∧
      ((∃ k < H, Hit weak (T k - phase α β k)) ↔
        Hit weak (T 0 - phase α β 0) ∨
        ∃ r ∈ rs ++ ss, ∃ k, r.contains k ∧ Hit weak (T k - phase α β k)) := by
  classical
  obtain ⟨rs, hr, vr, cr⟩ := record_compression α β hH
  obtain ⟨ss, hs, vs, cs⟩ := record_compression (-α) (-β) hH
  refine ⟨rs, ss, by omega, vr, vs, ?_⟩
  constructor
  · intro hex
    let k := Nat.find hex
    have hspec : k < H ∧ Hit weak (T k - phase α β k) := Nat.find_spec hex
    have hp : ∀ i < k, ¬ Hit weak (T i - phase α β i) :=
      fun i hi hh => Nat.find_min hex hi ⟨hi.trans hspec.1, hh⟩
    have hor := first_record (fun i hi => mono i k hi hspec.1) hspec.2 hp
    rcases hor with ha | ha
    · rcases (cr k).mp ⟨hspec.1,ha⟩ with he | ⟨r,hr',hc⟩
      · exact .inl (he ▸ hspec.2)
      · exact .inr ⟨r, List.mem_append.mpr (.inl hr'), k, hc, hspec.2⟩
    · rcases (cs k).mp ⟨hspec.1,ha⟩ with he | ⟨r,hr',hc⟩
      · exact .inl (he ▸ hspec.2)
      · exact .inr ⟨r, List.mem_append.mpr (.inr hr'), k, hc, hspec.2⟩
  · rintro (h | ⟨r,hr',k,hc,hk⟩)
    · exact ⟨0,hH,h⟩
    · refine ⟨k,?_,hk⟩
      rcases List.mem_append.mp hr' with h | h
      · exact ((vr r h).record hc).1
      · exact ((vs r h).record hc).1

/-- Reverse the order for an existence query, preserving the exact rotation. -/
theorem reverse_hits (α β : ℝ) (T : ℕ → ℝ) (weak : Bool) (H : ℕ) :
    (∃ k < H, Hit weak (T k - phase α β k)) ↔
    ∃ j < H, Hit weak (T (H - 1 - j) - phase (-α) (β - ((H-1 : ℕ) : ℝ) * α) j) := by
  have rev : ∀ j < H,
      phase (-α) (β - ((H-1 : ℕ) : ℝ) * α) j = phase α β (H - 1 - j) := by
    intro j hj
    unfold phase
    rw [Nat.cast_sub (show j ≤ H - 1 by omega)]
    ring_nf
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨H-1-k, by omega, ?_⟩
    rw [rev _ (by omega), show H-1-(H-1-k) = k by omega]
    exact h
  · rintro ⟨j,hj,h⟩
    rw [rev j hj] at h
    exact ⟨_, by omega, h⟩

end Recurrence.Records
