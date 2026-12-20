import Recurrence.Records
import Recurrence.ShortSearch
import Recurrence.Numerator
import Recurrence.Halves
import Recurrence.SignCover

/-!
# From a progression of records to bounded sign tests

A full progression spans less than one turn. Split each constant-sign
numerator interval in two so the angular span in each half is strictly
less than π. This avoids any special convention for an antipodal sample.
The number of intervals depends only on the formal ranks, even when
the original progression has exponentially many indices.
-/

noncomputable section
namespace Recurrence.ArcCover

open Real RealModes ShortArc Records Pieces Compression

/-- A conservative bound on the sign changes of the cleared expression. -/
def budget (a d : List Mode) : ℕ := 2 * (3 * rank a * rank d ^ 2 - 1)

/-- Move the starting index of a numerator interval to zero. -/
def localGap (A D : ℕ → ℝ) (θ δ : ℝ) (p : Piece) :=
  gap (fun i => A (p.start+i)) (fun i => D (p.start+i)) (θ - p.start*δ) δ

theorem localGap_eq (A D : ℕ → ℝ) (θ δ : ℝ) (p : Piece) (i : ℕ) :
    localGap A D θ δ p i = gap A D θ δ (p.start+i) := by
  unfold localGap gap wave
  rw [Nat.cast_add, add_mul, ← sub_sub]

/-- Two endpoints and a pivot computed from bisection on edge signs. -/
def chosen (A D : ℕ → ℝ) (θ δ : ℝ) (p : Piece) (i : ℕ) : Prop :=
  candidates (wronskian (weight p.last δ) (localGap A D θ δ p)) p.last i

theorem chosen_le {A D : ℕ → ℝ} {θ δ : ℝ} {p : Piece} {i : ℕ}
    (h : chosen A D θ δ p i) : i ≤ p.last := by
  rcases h with h | h | h
  · exact h ▸ Nat.zero_le _
  · exact h.le
  · exact h.1

theorem local_hit {A D : ℕ → ℝ} {θ δ : ℝ} {L : ℕ} {weak : Bool}
    {p : Piece} (hv : p.valid (numerator A D δ) L)
    (hl : 2 * p.last ≤ L) (hd : 0 ≤ δ) (hs : L * δ < 2 * π)
    (hp : ∀ j ≤ L, 0 < D j) {j : ℕ} (hj : j ≤ p.last)
    (hit : Hit weak (gap A D θ δ (p.start + j))) :
    ∃ i, chosen A D θ δ p i ∧ Hit weak (gap A D θ δ (p.start+i)) := by
  have span : (p.last:ℝ)*δ < π := by
    have h : (2:ℝ) * p.last ≤ L := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_right h hd]
  have valid := hv.1
  have pos : ∀ i ≤ p.last, 0 < D (p.start+i) := fun i hi => hp _ (by omega)
  have agree (i : ℕ) :
      numerator (fun k => A (p.start+k)) (fun k => D (p.start+k)) δ i =
        numerator A D δ (p.start+i) := by simp only [numerator, Nat.add_assoc]
  have hc := hv.2
  have table := three_candidates (a := fun k => A (p.start+k))
    (d := fun k => D (p.start+k)) (θ - p.start*δ) hd span pos
  have good : (∀ i, i+2 ≤ p.last →
        0 ≤ numerator (fun k => A (p.start+k)) (fun k => D (p.start+k)) δ i) ∨
      (∀ i, i+2 ≤ p.last →
        numerator (fun k => A (p.start+k)) (fun k => D (p.start+k)) δ i ≤ 0) := by
    simp only [agree]
    rcases hc with h|h
    · exact .inl fun i hi => h i (by omega)
    · exact .inr fun i hi => h i (by omega)
  obtain ⟨i, hi, hle⟩ := table good j hj
  change chosen A D θ δ p i at hi
  change localGap A D θ δ p i / _ ≤ localGap A D θ δ p j / _ at hle
  rw [localGap_eq, localGap_eq] at hle
  have hit' := (Hit.div (weight_pos hd span hj)).mpr hit
  exact ⟨i, hi, (Hit.div (weight_pos hd span (chosen_le hi))).mp (hit'.down hle)⟩

/-- A certified cover for the sign tests on a progression. -/
def Good (A D : ℕ → ℝ) (δ : ℝ) (L B : ℕ) (ps : List Piece) : Prop :=
  ps.length ≤ 2 * (B + 1) ∧
  (∀ p ∈ ps, p.valid (numerator A D δ) L ∧ 2*p.last ≤ L) ∧
  ∀ j ≤ L, ∃ p ∈ ps, ∃ i ≤ p.last, j = p.start + i

/-- Construct the numerator blocks by sign queries and split every block in half. -/
def computed (a d : List Mode) (δ : ℝ) (L : ℕ) : List Piece :=
  halves (SignCover.blocks (numeratorModes a d δ) L)

theorem computed_good (a d : List Mode) (δ : ℝ) (L : ℕ) :
    Good (evaluate a) (evaluate d) δ L (budget a d) (computed a d δ L) := by
  have h := SignCover.blocks_spec (numeratorModes a d δ) L
  rw [numerator_eval] at h
  have hr := numerator_rank a d δ
  exact halves_spec (h.1.trans (by unfold budget; omega))
    (fun p hp => (h.2.1 p hp).valid) h.2.2

theorem has_cover (a d : List Mode) (δ : ℝ) (L : ℕ) :
    ∃ ps, Good (evaluate a) (evaluate d) δ L (budget a d) ps :=
  ⟨_, computed_good a d δ L⟩

theorem hits_iff {A D : ℕ → ℝ} {θ δ : ℝ} {L B : ℕ} {weak : Bool} {ps : List Piece}
    (cert : Good A D δ L B ps) (hd : 0 ≤ δ) (hs : L*δ < 2*π)
    (hp : ∀ j ≤ L, 0 < D j) :
    (∃ j ≤ L, Hit weak (gap A D θ δ j)) ↔
      ∃ p ∈ ps, ∃ i, chosen A D θ δ p i ∧ Hit weak (gap A D θ δ (p.start+i)) := by
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨p,pm,i,hi,rfl⟩ := cert.2.2 j hj
    obtain ⟨hv,hl⟩ := cert.2.1 p pm
    exact ⟨p,pm,local_hit hv hl hd hs hp hi h⟩
  · rintro ⟨p,pm,i,hc,h⟩
    exact ⟨_, (Nat.add_le_add_left (chosen_le hc) _).trans (cert.2.1 p pm).1.1, h⟩

def delta (α : ℝ) (r : Run) : ℝ := jump α r.step * (2*π)
def angle (α β : ℝ) (r : Run) : ℝ := residual α β r.base * (2*π)
def index (r : Run) (j : ℕ) : ℕ := r.base + j*r.step
def samples (a : List Mode) (r : Run) := evaluate (sample r.base (r.step : ℤ) a)

theorem samples_eq (a : List Mode) (r : Run) (i : ℕ) :
    samples a r i = evaluate a (index r i) := by
  apply sample_eval
  simp [index, mul_comm]

theorem samples_budget (a d : List Mode) (r : Run) :
    budget (sample r.base r.step a) (sample r.base r.step d) ≤ budget a d := by
  have h₁ := sample_rank r.base r.step a
  have h₂ := sample_rank r.base r.step d
  unfold budget
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) (Nat.pow_le_pow_left h₂ 2)) _)

theorem span_lt_turn {α β : ℝ} {r : Run} {m : ℕ} (hv : r.valid α β m) :
    r.count * delta α r < 2*π := by
  have ha := (hv.2.2.2.2 r.count le_rfl).2
  have hz := residual_nonneg α β (r.base + r.count * r.step)
  have hu := residual_lt_one α β r.base
  have hb : (r.count:ℝ)*jump α r.step < 1 := by linarith
  unfold delta
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left (by positivity) hb

theorem phase_eq {α β : ℝ} {r : Run} {m j : ℕ} (hv : r.valid α β m) (hj : j ≤ r.count) :
    phase α β (index r j) = ShortArc.wave (angle α β r) (delta α r) j := by
  rw [phase_mod]
  unfold index
  rw [(hv.2.2.2.2 j hj).2]
  unfold ShortArc.wave angle delta
  rw [sub_mul, mul_assoc]

end Recurrence.ArcCover
