import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Compressing one-sided rotation records

The combinatorial part of Lemma 3. For arbitrary real parameters, the strict
lower records after time zero split into at most ⌊log₂ m⌋ + 2 arithmetic
progressions. On each progression residuals decrease exactly linearly.

The proof uses least witnesses. The size bound concerns the output list.
The cost of computing a least jump with ray operations is a separate question.
-/
noncomputable section

namespace Recurrence.Compression

/-- The residual in turns, always in the half-open unit interval. -/
def residual (α β : ℝ) (k : ℕ) : ℝ := Int.fract (β - k * α)

/-- Displacement of a jump of t steps, reduced modulo one turn. -/
def jump (α : ℝ) (t : ℕ) : ℝ := Int.fract (t * α)

/-- Strict lower record. Time zero is automatically a record. -/
def IsRecord (α β : ℝ) (k : ℕ) : Prop :=
  ∀ i, i < k → residual α β k < residual α β i

/-- Times base + j * step for 1 ≤ j ≤ count, excluding the initial anchor. -/
structure Run where
  base : ℕ
  step : ℕ
  count : ℕ
  deriving Repr

def Run.contains (r : Run) (k : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j ≤ r.count ∧ k = r.base + j * r.step

def Run.valid (α β : ℝ) (m : ℕ) (r : Run) : Prop :=
  0 < r.step ∧ 0 < r.count ∧ 0 < jump α r.step ∧
  r.base + r.count * r.step < m ∧
  ∀ j : ℕ, j ≤ r.count →
    IsRecord α β (r.base + j * r.step) ∧
    residual α β (r.base + j * r.step) =
      residual α β r.base - (j : ℝ) * jump α r.step

variable {α β : ℝ} {b t m n k j : ℕ}

theorem residual_nonneg (α β : ℝ) (k : ℕ) : 0 ≤ residual α β k :=
  Int.fract_nonneg _

theorem residual_lt_one (α β : ℝ) (k : ℕ) : residual α β k < 1 :=
  Int.fract_lt_one _

private theorem advance_raw (α β : ℝ) (b t : ℕ) :
    residual α β (b + t) = Int.fract (residual α β b - jump α t) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨⌊β - b * α⌋ - ⌊(t : ℝ) * α⌋, ?_⟩
  unfold residual jump Int.fract
  push_cast
  ring

theorem advance (h : jump α t ≤ residual α β b) :
    residual α β (b + t) = residual α β b - jump α t := by
  rw [advance_raw]
  apply Int.fract_eq_self.mpr
  have he : 0 ≤ jump α t := Int.fract_nonneg _
  exact ⟨sub_nonneg.mpr h, (sub_le_self _ he).trans_lt (residual_lt_one _ _ _)⟩

/-- A strict improvement allows an exact hit at zero, but excludes zero jumps. -/
theorem improves_iff (α β : ℝ) (b t : ℕ) :
    residual α β (b + t) < residual α β b ↔
      0 < jump α t ∧ jump α t ≤ residual α β b := by
  by_cases h : jump α t ≤ residual α β b
  · rw [advance h, and_iff_left h, sub_lt_self_iff]
  have hl := residual_nonneg α β b
  have hu : jump α t < 1 := Int.fract_lt_one _
  have hw : residual α β (b+t) = residual α β b - jump α t + 1 := by
    rw [advance_raw, ← Int.fract_add_one]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hw]
  constructor
  · intro h'; linarith
  · exact fun hh => (h hh.2).elim

/-- No shorter jump can intervene even after the current record decreases. -/
private theorem no_intervening
    (hmin : ∀ s : ℕ, 0 < s → s < t → ¬(0 < jump α s ∧ jump α s ≤ residual α β b))
    (hle : residual α β n ≤ residual α β b) (h₁ : n < k) (h₂ : k < n + t) :
    residual α β n ≤ residual α β k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₁.le
  by_contra! h
  obtain ⟨hs, hr⟩ := (improves_iff α β n s).mp h
  exact hmin s (by omega) (by omega) ⟨hs, hr.trans hle⟩


theorem prefix_records (hb : IsRecord α β b) (he : 0 < jump α t)
    (hmin : ∀ s : ℕ, 0 < s → s < t → ¬(0 < jump α s ∧ jump α s ≤ residual α β b))
    (j : ℕ) (hp : (j : ℝ) * jump α t ≤ residual α β b) :
    IsRecord α β (b + j * t) ∧
    residual α β (b + j * t) = residual α β b - (j : ℝ) * jump α t ∧
    ∀ k, b < k → k ≤ b + j * t → IsRecord α β k →
      ∃ i : ℕ, 0 < i ∧ i ≤ j ∧ k = b + i * t := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨hb, trivial, fun k hk hkb _ => (not_lt.mpr hkb hk).elim⟩
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hp
    obtain ⟨hrec, hres, hall⟩ := ih (by linarith)
    have h₀ : 0 ≤ (j : ℝ) * jump α t := mul_nonneg (Nat.cast_nonneg _) he.le
    have hsmall : residual α β (b + j * t) ≤ residual α β b := by linarith
    have hmove := advance (b := b + j * t) (α := α) (β := β) (t := t) (by linarith)
    have hd : residual α β (b + j * t + t) < residual α β (b + j * t) := by linarith
    rw [Nat.succ_mul, ← Nat.add_assoc]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases lt_trichotomy i (b + j*t) with hi'|hi'|hi'
      · exact hd.trans (hrec i hi')
      · rw [hi']; exact hd
      · exact hd.trans_le (no_intervening hmin hsmall hi' hi)
    · rw [Nat.cast_succ, hmove, hres]
      ring
    · intro k hk hkb hkr
      by_cases h : k ≤ b + j * t
      · obtain ⟨i, hi, hi', hk'⟩ := hall k hk h hkr
        exact ⟨i, hi, by omega, hk'⟩
      rcases hkb.eq_or_lt with hke|hkl
      · exact ⟨j+1, by omega, le_rfl, by rw [Nat.succ_mul, ← Nat.add_assoc]; exact hke⟩
      · exact (not_lt.mpr (no_intervening hmin hsmall (by omega) hkl)
          (hkr _ (by omega))).elim

/-- Two successively better steps give a nonzero integral determinant. -/
theorem jump_separation {s : ℕ} (hts : t < s) (hsm : s < m)
    (hes : 0 < jump α s) (het : jump α s < jump α t) :
    1 < (m : ℝ) * jump α t := by
  let z : ℤ := (t : ℤ) * ⌊(s : ℝ) * α⌋ - (s : ℤ) * ⌊(t : ℝ) * α⌋
  have hz : (z : ℝ) = (s : ℝ) * jump α t - (t : ℝ) * jump α s := by
    unfold z jump Int.fract
    push_cast
    ring
  have hts' : (t : ℝ) < s := by exact_mod_cast hts
  have hsm' : (s : ℝ) < m := by exact_mod_cast hsm
  have hz₀ : (0 : ℝ) < z := by
    rw [hz]
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hts' hes).trans_le
      (mul_le_mul_of_nonneg_left het.le (Nat.cast_nonneg _)))
  have hzi : (0 : ℤ) < z := by exact_mod_cast hz₀
  have hz₁ : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  rw [hz] at hz₁
  exact lt_of_le_of_lt (hz₁.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hes.le)))
    (mul_lt_mul_of_pos_right hsm' (hes.trans het))


private def HasLater (α β : ℝ) (m b : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ b + t < m ∧ 0 < jump α t ∧ jump α t ≤ residual α β b

private theorem hasLater_of_record (hbk : b < k) (hkm : k < m) (hk : IsRecord α β k) :
    HasLater α β m b := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hbk.le
  exact ⟨s, by omega, hkm, (improves_iff _ _ _ _).mp (hk b hbk)⟩

/-- A maximal run exhausts the records up to its last point. If any record remains,
the residual has more than halved and the original residual was greater than 1/m. -/
private theorem maximal_run (hb : IsRecord α β b) (hex : HasLater α β m b) :
    ∃ t j : ℕ, (Run.mk b t j).valid α β m ∧
    (∀ k, b < k → k ≤ b + j * t → IsRecord α β k → (Run.mk b t j).contains k) ∧
    (HasLater α β m (b + j * t) →
      2 * residual α β (b + j * t) < residual α β b ∧ 1 < (m : ℝ) * residual α β b) := by
  classical
  unfold HasLater at hex
  let t := Nat.find hex
  obtain ⟨ht, hfit, he, hle⟩ :
      0 < t ∧ b + t < m ∧ 0 < jump α t ∧ jump α t ≤ residual α β b :=
    Nat.find_spec hex
  have hmin : ∀ s : ℕ, 0 < s → s < t → ¬(0 < jump α s ∧ jump α s ≤ residual α β b) := by
    intro s hs hst h
    exact Nat.find_min hex hst ⟨hs, by omega, h⟩
  let P := fun i : ℕ => b + i*t < m ∧ (i : ℝ) * jump α t ≤ residual α β b
  have h1 : P 1 := by simpa [P] using And.intro hfit hle
  let j := Nat.findGreatest P m
  have hj : 1 ≤ j := Nat.le_findGreatest (by omega) h1
  obtain ⟨hjm, hr⟩ : P j := Nat.findGreatest_spec (by omega) h1
  obtain ⟨_, hres, hall⟩ := prefix_records hb he hmin j hr
  refine ⟨t, j, ⟨ht, hj, he, hjm, ?_⟩, hall, ?_⟩
  · intro i hi
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
    have hip := (mul_le_mul_of_nonneg_right hi' he.le).trans hr
    obtain ⟨hrec, hlin, _⟩ := prefix_records hb he hmin i hip
    exact ⟨hrec, hlin⟩
  rintro ⟨s, hs, hsm, hes, hsl⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hdrop : jump α t ≤ (j : ℝ) * jump α t := by
    simpa using mul_le_mul_of_nonneg_right hj' he.le
  have hts : t ≤ s := by
    by_contra! h
    exact hmin s hs h ⟨hes, by linarith⟩
  have hnext : b + (j+1) * t < m := by rw [Nat.succ_mul]; omega
  have hjt : j ≤ j * t := by simpa using Nat.mul_le_mul_left j ht
  have hstop : ¬ P (j+1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (by omega)
  have hsmall : residual α β (b + j * t) < jump α t := by
    by_contra! h
    apply hstop
    refine ⟨hnext, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith
  have hst : jump α s < jump α t := hsl.trans_lt hsmall
  have hts' : t < s := hts.lt_of_ne (fun e => hst.ne (congrArg (jump α) e.symm))
  have hsep := jump_separation (m := m) hts' (by omega) hes hst
  exact ⟨by linarith, hsep.trans_le (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))⟩


/-- Each run ends at or before the anchor of every later run.
The anchor itself is not included, so the runs are pairwise disjoint. -/
def Ordered (rs : List Run) : Prop :=
  rs.Pairwise fun x y => x.base + x.count * x.step ≤ y.base

private def Cover (α β : ℝ) (m b : ℕ) (rs : List Run) : Prop :=
  Ordered rs ∧ (∀ r ∈ rs, b ≤ r.base ∧ r.valid α β m) ∧
    ∀ k, b < k → k < m → IsRecord α β k → ∃ r ∈ rs, r.contains k

private theorem empty_cover (h : ¬HasLater α β m b) : Cover α β m b [] := by
  refine ⟨List.Pairwise.nil, by simp, ?_⟩
  intro k hbk hkm hk
  exact (h (hasLater_of_record hbk hkm hk)).elim

private theorem pack (d : ℕ) (hb : IsRecord α β b)
    (hf : (m : ℝ) * residual α β b < 2^d) :
    ∃ rs : List Run, rs.length ≤ d + 1 ∧ Cover α β m b rs := by
  induction d using Nat.strong_induction_on generalizing b with
  | ind d ih =>
    by_cases hex : HasLater α β m b
    · obtain ⟨t, j, hv, hall, hdrop⟩ := maximal_run hb hex
      have hrec : IsRecord α β (b + j * t) := (hv.2.2.2.2 j le_rfl).1
      obtain ⟨rs, hlen, hsort, hvalid, hcover⟩ :
          ∃ rs : List Run, rs.length ≤ d ∧ Cover α β m (b + j*t) rs := by
        by_cases hn : HasLater α β m (b + j*t)
        · obtain ⟨hhalf, hsep⟩ := hdrop hn
          cases d with
          | zero => rw [pow_zero] at hf; exact (lt_asymm hf hsep).elim
          | succ d =>
            rw [pow_succ] at hf
            have hnext : (m : ℝ) * residual α β (b + j*t) < 2^d := by
              have hmul := mul_le_mul_of_nonneg_left hhalf.le (Nat.cast_nonneg (α := ℝ) m)
              linarith
            exact ih d (by omega) hrec hnext
        · exact ⟨[], Nat.zero_le _, empty_cover hn⟩
      refine ⟨Run.mk b t j :: rs, ?_, ?_, ?_, ?_⟩
      · simpa using Nat.succ_le_succ hlen
      · exact List.Pairwise.cons (fun r hr => (hvalid r hr).1) hsort
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨le_rfl, hv⟩
        · obtain ⟨hrb, hrv⟩ := hvalid _ hr'
          exact ⟨(Nat.le_add_right b _).trans hrb, hrv⟩
      · intro k hbk hkm hk
        by_cases h : k ≤ b + j*t
        · exact ⟨_, List.mem_cons_self, hall k hbk h hk⟩
        · obtain ⟨r, hr, hrc⟩ := hcover k (by omega) hkm hk
          exact ⟨r, List.mem_cons_of_mem _ hr, hrc⟩
    · exact ⟨[], Nat.zero_le _, empty_cover hex⟩

/-- A point of a valid run is a record strictly inside the horizon. -/
theorem Run.valid.record {r : Run} (hv : r.valid α β m) (hk : r.contains k) :
    k < m ∧ IsRecord α β k := by
  obtain ⟨i, _, hi, rfl⟩ := hk
  have hmul := Nat.mul_le_mul_right r.step hi
  exact ⟨(Nat.add_le_add_left hmul _).trans_lt hv.2.2.2.1, (hv.2.2.2.2 i hi).1⟩

/-- Logarithmic compression with increasing, disjoint progressions.
No irrationality or genericity assumption is needed. -/
theorem record_compression_ordered (α β : ℝ) {m : ℕ} (hm : 0 < m) :
    ∃ rs : List Run, rs.length ≤ Nat.log 2 m + 2 ∧ Ordered rs ∧
      (∀ r ∈ rs, r.valid α β m) ∧
      ∀ k : ℕ, k < m ∧ IsRecord α β k ↔ k = 0 ∨ ∃ r ∈ rs, r.contains k := by
  have hzero : IsRecord α β 0 := by intro i hi; omega
  have hpow : (m : ℝ) < 2^(Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) m
  have hf : (m : ℝ) * residual α β 0 < 2^(Nat.log 2 m + 1) :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (residual_lt_one α β 0).le).trans_lt hpow
  obtain ⟨rs, hlen, hsort, hvalid, hcover⟩ := pack _ hzero hf
  refine ⟨rs, hlen, hsort, fun r hr => (hvalid r hr).2, ?_⟩
  intro k
  constructor
  · rintro ⟨hkm, hk⟩
    by_cases hk₀ : k = 0
    · exact Or.inl hk₀
    · exact Or.inr (hcover k (by omega) hkm hk)
  · rintro (rfl | ⟨r, hr, hrc⟩)
    · exact ⟨hm, hzero⟩
    · exact (hvalid r hr).2.record hrc

/-- The set of strict one-sided rotation records is exactly time zero plus
at most floor(log₂ m) + 2 valid arithmetic progressions. -/
theorem record_compression (α β : ℝ) {m : ℕ} (hm : 0 < m) :
    ∃ rs : List Run, rs.length ≤ Nat.log 2 m + 2 ∧
      (∀ r ∈ rs, r.valid α β m) ∧
      ∀ k : ℕ, k < m ∧ IsRecord α β k ↔ k = 0 ∨ ∃ r ∈ rs, r.contains k := by
  obtain ⟨rs, hlen, _, hv, hc⟩ := record_compression_ordered α β hm
  exact ⟨rs, hlen, hv, hc⟩

end Recurrence.Compression
