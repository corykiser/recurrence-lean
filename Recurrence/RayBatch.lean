import Recurrence.Batch

/-!
# Certifying the circular arithmetic behind the batch predicates

Angles are in turns, represented here by their ordered representatives.
The operations in the decision procedure are addition modulo one, inversion
modulo one and comparisons. The implementation of those primitives by
Cartesian rays or integer arithmetic circuits is outside this file.
-/

noncomputable section
namespace Recurrence.Jump
open Classical

/-- Return none on a wrap. A previously wrapped sum stays wrapped. -/
def addRay : Option ℝ → Option ℝ → Option ℝ
  | some a, some b =>
    let z := Int.fract (a+b)
    if z < a then none else some z
  | _, _ => none

private def clip (a : ℝ) : Option ℝ := if a < 1 then some a else none

private theorem addRay_clip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    addRay (clip a) (clip b) = clip (a+b) := by
  by_cases h : a+b < 1
  · have ha' : a < 1 := by linarith
    have hb' : b < 1 := by linarith
    have hf := Int.fract_eq_self.mpr ⟨add_nonneg ha hb, h⟩
    simp [clip, ha', hb', h, addRay, hf, not_lt.mpr (le_add_of_nonneg_right hb)]
  · by_cases ha' : a < 1
    · by_cases hb' : b < 1
      · have hf : Int.fract (a+b) = a+b-1 := by
          rw [← Int.fract_sub_one]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        have hw : a+b-1 < a := by linarith
        simp [clip, ha', hb', h, addRay, hf, hw]
      · simp [clip, ha', hb', h, addRay]
    · simp [clip, ha', h, addRay]

/-- At most two checked additions per level. An input bit of zero adds
only the previous value to itself. -/
def multiple (a : ℝ) : ℕ → ℕ → Option ℝ
  | 0, _ => some 0
  | d+1, k =>
    let z := multiple a d (k/2)
    let w := addRay z z
    if k%2 = 0 then w else addRay w (some a)

private theorem multiple_clip {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {d k : ℕ} (hk : k < 2^d) :
    multiple a d k = clip (k*a) := by
  induction d generalizing k with
  | zero =>
    rw [pow_zero] at hk
    have h : k = 0 := by omega
    simp [multiple, h, clip]
  | succ d ih =>
    rw [pow_succ] at hk
    have hsmall : k / 2 < 2^d := by omega
    have hnn : 0 ≤ (↑(k/2 : ℕ) : ℝ)*a := mul_nonneg (Nat.cast_nonneg _) ha
    simp only [multiple, ih hsmall, addRay_clip hnn hnn]
    split_ifs with h
    · have he : (k : ℝ) = ↑(k/2 : ℕ) + (↑(k/2 : ℕ) : ℝ) := by
        exact_mod_cast (show k = k/2 + k/2 by omega)
      rw [he, add_mul]
    · have he : (k : ℝ) = ↑(k/2 : ℕ) + (↑(k/2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k = k/2 + k/2 + 1 by omega)
      have hc : some a = clip a := by simp [clip, ha']
      rw [hc, addRay_clip (add_nonneg hnn hnn) ha, he, add_mul, add_mul, one_mul]

/-- Test a strict unwrapped threshold using a bit-length budget. -/
def below (a b : ℝ) (k : ℕ) : Bool :=
  match multiple a (Bisect.bits k) k with
  | none => false
  | some z => decide (z < b)

theorem below_iff {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : b ≤ 1) (k : ℕ) :
    below a b k = true ↔ (k : ℝ)*a < b := by
  unfold below
  rw [multiple_clip ha ha' (Bisect.lt_two_pow_bits k)]
  unfold clip
  split_ifs with h
  · exact decide_eq_true_iff
  · simp [not_lt.mpr (hb.trans (le_of_not_gt h))]


/-- Given a live state, the second bound in the lower batch is an ordinary
strict comparison against the clockwise distance from R to the lower ray. -/
def rayTests (R : ℝ) (x : Frame) (k : ℕ) : Bool :=
  if x.v < x.u then
    below x.v x.u k && below x.v (Int.fract (x.u - R)) (k-1)
  else
    below x.u x.v k

theorem rayTests_iff {α R : ℝ} {x : Frame} {N k : ℕ}
    (hx : Basis α x) (hv : x.v ≤ 1) (hR : 0 ≤ R) (hl : Live R N x) (hk : 0 < k) :
    rayTests R x k = true ↔ tests R x k := by
  unfold rayTests tests
  split_ifs with h
  · have hR' := hl.1
    have hu := hx.ult
    have hsub : x.u - R < 1 := by linarith
    have hsub' := Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hR'.le, hsub⟩
    have hv' := h.trans hu
    rw [Bool.and_eq_true, hsub', below_iff hx.vpos.le hv' hu.le,
      below_iff hx.vpos.le hv' hsub.le, Nat.cast_sub hk, Nat.cast_one]
    unfold LowerOK
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁, by linarith⟩
  · exact below_iff hx.upos.le hx.ult hv k

/-- The upper ray begins below one on a nonintegral rotation. -/
theorem start_v_le (α : ℝ) : (start α).v ≤ 1 :=
  sub_le_self _ (Int.fract_nonneg _)

/-- Every basis update preserves the upper ray bound. -/
theorem batch_v_le {α R : ℝ} {x : Frame} {N : ℕ}
    (hx : Basis α x) (hv : x.v ≤ 1) : (batch R N x).v ≤ 1 := by
  unfold batch
  split_ifs
  · exact hv
  · exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hx.upos.le)).trans hv

/-- Bisection query for the first rejected multiplier. -/
def rayExceeded (R : ℝ) (x : Frame) (k : ℕ) : Bool :=
  decide (0 < k) && !(rayTests R x k)

theorem rayExceeded_eq {α R : ℝ} {x : Frame} {N : ℕ}
    (hx : Basis α x) (hv : x.v ≤ 1) (hR : 0 ≤ R) (hl : Live R N x) :
    rayExceeded R x = exceeded (tests R x) := by
  funext k
  by_cases hk : 0 < k
  · have hh := rayTests_iff hx hv hR hl hk
    apply Bool.eq_iff_iff.mpr
    simp only [rayExceeded, exceeded, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.eq_false_iff]
    exact and_congr_right (fun _ => not_congr hh)
  · simp [rayExceeded, exceeded, hk]

/-- A Euclidean update computed with bisection on circular comparisons. -/
def rayBatch (R : ℝ) (N : ℕ) (x : Frame) : Frame :=
  let k := (Bisect.first (rayExceeded R x) N).getD N
  if x.v < x.u then x.lower k else x.upper k

/-- The circular step implements the very same bounded maximum as the jump
search. Each of the at most bits(N) queries uses at most two comparisons
against a multiple, each computed in at most bits(N) doubling levels. -/
theorem rayBatch_spec {α R : ℝ} {x : Frame} {N : ℕ}
    (hx : Basis α x) (hv : x.v ≤ 1) (hR : 0 ≤ R) (hl : Live R N x) :
    rayBatch R N x = batch R N x ∧
      (Bisect.queries (rayExceeded R x) N).length ≤ Bisect.bits N ∧
      ∀ k ∈ Bisect.queries (rayExceeded R x) N,
        0 < k ∧ Bisect.bits k ≤ Bisect.bits N ∧ Bisect.bits (k-1) ≤ Bisect.bits N := by
  refine ⟨?_, Bisect.queries_length_le _ _, ?_⟩
  · unfold rayBatch
    rw [rayExceeded_eq hx hv hR hl]
    exact (bisectBatch_spec hx R N).1
  · intro k hk
    obtain ⟨hk₀, hkN⟩ := Bisect.query_in_range hk
    have hlt := hkN.trans_lt (Bisect.lt_two_pow_bits N)
    exact ⟨hk₀, Bisect.bits_le_of_lt_two_pow hlt,
      Bisect.bits_le_of_lt_two_pow ((Nat.sub_le _ _).trans_lt hlt)⟩

end Recurrence.Jump
