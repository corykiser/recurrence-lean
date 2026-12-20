import Recurrence.BoundedModels
import Recurrence.RecurrenceCost

/-!
# A uniform comparison theorem for the bounded order-four problem

The search tests a rational transient and both parity models. Its comparison
budget includes constructing all amplitude, direction, record and arc covers.
Only the horizon appears in the final bound. This is a bound for the search
after the two models have been obtained, with algebraic tests as primitives.
-/

noncomputable section
namespace Recurrence.Complexity

open FromRecurrence Bisect RealModes ConstructionCost

/-- Extra cover costs for a given parity offset, summed over the actual
adaptive trace of the recurrence search. -/
def buildParity (x : Input) (e o m : Model) (d H : ℕ) : ℕ :=
  ((queries (prefixTest x.seq x.E.order e o) H).map fun n =>
    prefixCost m.a (constant m.b) m.α m.β (parityLength d n)).sum

private theorem sum_upper (s : List ℕ) (f : ℕ → ℕ) (k : ℕ)
    (h : ∀ n ∈ s, f n ≤ k) : (s.map f).sum ≤ s.length*k := by
  induction s with
  | nil => simp
  | cons n s ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)))
      (h _ (List.mem_cons_self ..))

theorem buildParity_le (x : Input) (e o m : Model) (d H : ℕ) (hr : rank m.a ≤ 41) :
    buildParity x e o m d H ≤ 1563*(bits H + 42)^12 := by
  let X := bits H + 42
  let s := queries (prefixTest x.seq x.E.order e o) H
  have hl : s.length ≤ X := (queries_length_le _ _).trans (by dsimp [X]; omega)
  refine le_trans (b := X*(1563*X^11)) ?_ (le_of_eq (by dsimp [X]; ring))
  refine le_trans (sum_upper _ _ (1563*X^11) ?_) (Nat.mul_le_mul_right _ hl)
  intro n hn
  have hn' := (query_in_range hn).2
  have hle : parityLength d n ≤ H := by unfold parityLength; omega
  have hb := SearchCost.bits_le hle (le_refl (bits H))
  exact prefixCost_le _ _ _ _ _ (by dsimp [X]; omega)
    (by rw [constant_rank]; dsimp [X]; omega) (by dsimp [X]; omega)

def withCovers (x : Input) (e o : Model) (H : ℕ) : Option ℕ × ℕ :=
  let r := measuredSearch x x.E.order e o H
  (r.1, r.2 + buildParity x e o e x.E.order H + buildParity x e o o (x.E.order+1) H)

def orderFourBudget (H : ℕ) := 4*bits H + 4896*(bits H + 42)^12

private theorem base_bound (d A B t : ℕ) (hd : d ≤ 4) (ha : A ≤ 41) (hb : B ≤ 41) :
    parityBudget d A B t ≤ 4*t + 1770*(t+42)^12 := by
  let X := t+42
  have h (r : ℕ) (hr : r ≤ 41) :
      885*(r+1)^2*2^4*(t+1)^3 ≤ 885*X^12 := by
    calc
      _ ≤ 885*X^2*X^4*X^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by dsimp [X]; omega) _))
          (Nat.pow_le_pow_left (by dsimp [X]; omega) _))
          (Nat.pow_le_pow_left (by dsimp [X]; omega) _)
      _ = 885*X^9 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp [X]; omega) (by decide))
  have ht := Nat.mul_le_mul_left t hd
  rw [Nat.mul_comm t 4] at ht
  have h₁ := h A ha
  have h₂ := h B hb
  dsimp only [X] at h₁ h₂
  unfold parityBudget
  omega

theorem withCovers_le (x : Input) (e o : Model) (H : ℕ)
    (hd : x.E.order ≤ 4) (he : rank e.a ≤ 41) (ho : rank o.a ≤ 41) :
    (withCovers x e o H).2 ≤ orderFourBudget H := by
  have h := (measuredSearch_le x x.E.order e o H).trans (base_bound _ _ _ _ hd he ho)
  have h₁ := buildParity_le x e o e x.E.order H he
  have h₂ := buildParity_le x e o o (x.E.order+1) H ho
  simp only [withCovers, orderFourBudget]
  omega

/-- One pair of models works for *all* horizons with a bound independent of
the particular recurrence. The exceptional branch is a sound rejection for
infinite Positivity, without a bound on its first negative index. -/
theorem orderFour_comparison_bound (x : Input) (hd : x.E.order ≤ 4) :
    (¬ Admissible x ∧ ¬ Positive4 x.encode) ∨
    ∃ e o : Model, Admissible x ∧ Represents x.seq x.E.order e o ∧ ∀ H : ℕ,
      let r := withCovers x e o H
      (match r.1 with
        | none => ∀ i < H, 0 ≤ x.seq i
        | some i => i < H ∧ x.seq i < 0 ∧ ∀ j < i, 0 ≤ x.seq j) ∧
      r.2 ≤ 4*bits H + 4896*(bits H + 42)^12 := by
  by_cases ha : Admissible x
  · obtain ⟨e,o,he,ho,hr⟩ := bounded_models x hd ha
    exact .inr ⟨e,o,ha,hr,fun H => ⟨(measuredSearch_spec hr H).1,
      withCovers_le x e o H hd he ho⟩⟩
  · exact .inl ⟨ha, RejectReason.sound (.inr ⟨x,rfl,hd,ha⟩)⟩

end Recurrence.Complexity
