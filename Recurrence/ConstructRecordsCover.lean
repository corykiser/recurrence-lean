import Recurrence.ConstructRecords

/-!
# Constructive record covers

A call to `enumerate` stores one maximal progression and then jumps to its
last point. A halving argument and an integral determinant ensure that the
fixed recursion depth is sufficient even for rational rotations and exact
equality. The initial sample is separate and the horizon is exclusive.
-/

namespace Recurrence.ConstructRecords
open Compression

/-- Bounded recursion, with no minimization over a mathematical predicate. -/
def enumerate (cmp : Compare) (m : ℕ) : ℕ → ℕ → List Run
  | 0, _ => []
  | d+1, b =>
    match first cmp (B b) (m-(b+1)) with
    | none => []
    | some t =>
      let j := lengthFor cmp b t m
      ⟨b,t,j⟩ :: enumerate cmp m d (b+j*t)

/-- Construct all strict record runs after time zero. -/
def runs (cmp : Compare) (m : ℕ) := enumerate cmp m (Bisect.bits m + 1) 0

theorem enumerate_length (cmp : Compare) (m d b : ℕ) :
    (enumerate cmp m d b).length ≤ d := by
  induction d generalizing b with
  | zero => exact le_rfl
  | succ d ih =>
    rw [enumerate]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem runs_length (cmp : Compare) (m : ℕ) :
    (runs cmp m).length ≤ Bisect.bits m + 1 := enumerate_length ..

variable {cmp : Compare} {α β : ℝ} {m b t k : ℕ}

/-- A further strict improvement exists within the horizon. -/
def Later (α β : ℝ) (m b : ℕ) : Prop :=
  ∃ t, Jump.Eligible α (residual α β b) (m-(b+1)) t

theorem none_iff (hc : Accurate cmp α β) (m b : ℕ) :
    first cmp (B b) (m-(b+1)) = none ↔ ¬Later α β m b := by
  have h := first_spec hc b (m-(b+1))
  cases hq : first cmp (B b) (m-(b+1)) with
  | none =>
    rw [hq] at h
    exact ⟨fun _ ⟨t, ht⟩ => h t ht, fun _ => rfl⟩
  | some q =>
    rw [hq] at h
    exact ⟨by simp, fun hn => (hn ⟨q,h.1⟩).elim⟩

theorem maximal (hc : Accurate cmp α β) (hb : IsRecord α β b)
    (ht' : first cmp (B b) (m-(b+1)) = some t) :
    let j := lengthFor cmp b t m
    (Run.mk b t j).valid α β m ∧
    (∀ k, b < k → k ≤ b + j * t → IsRecord α β k → (Run.mk b t j).contains k) ∧
    (Later α β m (b + j * t) →
      2 * residual α β (b + j * t) < residual α β b ∧ 1 < (m : ℝ) * residual α β b) := by
  classical
  have hh := first_spec hc b (m-(b+1))
  rw [ht'] at hh
  obtain ⟨⟨ht, htime, he, hle⟩, hleast⟩ := hh
  have hfit : b + t < m := by omega
  have hmin : ∀ s : ℕ, 0 < s → s < t → ¬(0 < jump α s ∧ jump α s ≤ residual α β b) := by
    intro s hs hst h
    exact (not_le_of_gt hst) (hleast s ⟨hs, by omega, h⟩)
  rw [lengthFor_eq hc]
  let P := Fits α β b t m
  have h1 : P 1 := by simpa [P, Fits] using And.intro hfit hle
  let j := Nat.findGreatest P m
  have hj : 1 ≤ j := Nat.le_findGreatest (by omega) h1
  obtain ⟨hjm, hr⟩ : P j := Nat.findGreatest_spec (by omega) h1
  obtain ⟨_, hres, hall⟩ := prefix_records hb he hmin j hr
  refine ⟨⟨ht, hj, he, hjm, ?_⟩, hall, ?_⟩
  · intro i hi
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
    have hip := (mul_le_mul_of_nonneg_right hi' he.le).trans hr
    obtain ⟨hrec, hlin, _⟩ := prefix_records hb he hmin i hip
    exact ⟨hrec, hlin⟩
  change Later α β m (b + j * t) → _
  rintro ⟨s, hs, hsm, hes, hsl⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hdrop : jump α t ≤ (j : ℝ) * jump α t := by
    simpa using mul_le_mul_of_nonneg_right hj' he.le
  have hts : t ≤ s := hleast s ⟨hs, by omega, hes, by linarith⟩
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
  change 2 * residual α β (b+j*t) < _ ∧ _
  exact ⟨by linarith, hsep.trans_le (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))⟩

def Cover (α β : ℝ) (m b : ℕ) (rs : List Run) : Prop :=
  Ordered rs ∧ (∀ r ∈ rs, b ≤ r.base ∧ r.valid α β m) ∧
    ∀ k, b < k → k < m → IsRecord α β k → ∃ r ∈ rs, r.contains k

private theorem empty_cover (h : ¬Later α β m b) : Cover α β m b [] := by
  refine ⟨List.Pairwise.nil, by simp, ?_⟩
  intro k hbk hkm hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hbk.le
  exact (h ⟨s, by omega, by omega, (improves_iff _ _ _ _).mp (hk b hbk)⟩).elim

private theorem terminal (hc : Accurate cmp α β) (h : ¬Later α β m b) (d : ℕ) :
    Cover α β m b (enumerate cmp m d b) := by
  cases d with
  | zero => exact empty_cover h
  | succ d =>
    rw [enumerate, (none_iff hc m b).mpr h]
    exact empty_cover h

theorem enumerate_spec (hc : Accurate cmp α β) (d : ℕ) (hb : IsRecord α β b)
    (hf : (m : ℝ) * residual α β b < 2^d) :
    Cover α β m b (enumerate cmp m (d+1) b) := by
  induction d using Nat.strong_induction_on generalizing b with
  | ind d ih =>
    rw [enumerate]
    cases ht : first cmp (B b) (m-(b+1)) with
    | none => exact empty_cover ((none_iff hc m b).mp ht)
    | some t =>
      let j := lengthFor cmp b t m
      obtain ⟨hv, hall, hdrop⟩ := maximal hc hb ht
      have hrec : IsRecord α β (b+j*t) := (hv.2.2.2.2 j le_rfl).1
      obtain ⟨hsort, hvalid, hcover⟩ :
          Cover α β m (b+j*t) (enumerate cmp m d (b+j*t)) := by
        by_cases hn : Later α β m (b+j*t)
        · obtain ⟨hhalf, hsep⟩ := hdrop hn
          cases d with
          | zero => rw [pow_zero] at hf; exact (lt_asymm hf hsep).elim
          | succ d =>
            rw [pow_succ] at hf
            have hnext : (m : ℝ) * residual α β (b+j*t) < 2^d := by
              have hmul := mul_le_mul_of_nonneg_left hhalf.le (Nat.cast_nonneg (α := ℝ) m)
              change (m : ℝ) * (2 * residual α β (b+j*t)) ≤ _ at hmul
              linarith
            exact ih d (by omega) hrec hnext
        · exact terminal hc hn d
      refine ⟨List.Pairwise.cons (fun r hr => (hvalid r hr).1) hsort, ?_, ?_⟩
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

/-- Output is ordered, disjoint, short and covers exactly the strict records. -/
theorem runs_spec (hc : Accurate cmp α β) (hm : 0 < m) :
    let rs := runs cmp m
    rs.length ≤ Bisect.bits m + 1 ∧ Ordered rs ∧
      (∀ r ∈ rs, r.valid α β m) ∧
      ∀ k : ℕ, k < m ∧ IsRecord α β k ↔ k = 0 ∨ ∃ r ∈ rs, r.contains k := by
  have hzero : IsRecord α β 0 := by intro i hi; omega
  have hpow : (m : ℝ) < 2^(Bisect.bits m) := by exact_mod_cast Bisect.lt_two_pow_bits m
  have hf : (m : ℝ) * residual α β 0 < 2^(Bisect.bits m) :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (residual_lt_one α β 0).le).trans_lt hpow
  obtain ⟨hsort, hvalid, hcover⟩ := enumerate_spec hc _ hzero hf
  refine ⟨runs_length .., hsort, fun r hr => (hvalid r hr).2, ?_⟩
  intro k
  constructor
  · rintro ⟨hkm, hk⟩
    by_cases hk₀ : k = 0
    · exact Or.inl hk₀
    · exact Or.inr (hcover k (by omega) hkm hk)
  · rintro (rfl | ⟨r, hr, hrc⟩)
    · exact ⟨hm, hzero⟩
    · exact (hvalid r hr).2.record hrc

noncomputable def realCmp (α β : ℝ) : Compare :=
  fun x y => decide (turn α β x < turn α β y)

theorem realCmp_spec (α β : ℝ) : Accurate (realCmp α β) α β :=
  fun _ _ => decide_eq_true_iff

end Recurrence.ConstructRecords
