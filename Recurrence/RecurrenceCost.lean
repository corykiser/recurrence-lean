import Recurrence.Complexity
import Recurrence.SearchCost

/-!
# Cost of the parity search on a recurrence

We charge for the initial comparisons and both parity queries on each prefix
in the outer trace. The cost of generating the two models and all covers is
outside this count. No bound on the ranks of those models is assumed here.
-/

noncomputable section
namespace Recurrence.Complexity

open FromRecurrence RealModes Bisect SearchCost

def modelQuery (m : Model) (n : ℕ) :=
  measuredQuery m.a (constant m.b) m.α m.β false n

theorem modelQuery_eq (m : Model) (n : ℕ) : (modelQuery m n).1 = m.query n :=
  query_answer m.a (constant m.b) m.α m.β false n

def measuredPrefix (x : Input) (d : ℕ) (e o : Model) (n : ℕ) : Bool × ℕ :=
  let even := modelQuery e (parityLength d n)
  let odd := modelQuery o (parityLength (d+1) n)
  let init := (List.range (min n d)).any (fun k => decide (x.seq k < 0))
  (init || even.1 || odd.1, min n d + even.2 + odd.2)

theorem measuredPrefix_eq (x : Input) (d : ℕ) (e o : Model) (n : ℕ) :
    (measuredPrefix x d e o n).1 = prefixTest x.seq d e o n := by
  simp only [measuredPrefix, modelQuery_eq, prefixTest]

/-- One outer query charge plus each component cost. -/
def prefixBudget (d A B t : ℕ) :=
  1 + (d + prefixBound A 1 t + prefixBound B 1 t)

private theorem model_bound (m : Model) (d : ℕ) {n H : ℕ} (hn : n ≤ H) :
    (modelQuery m (parityLength d n)).2 ≤ prefixBound (rank m.a) 1 (bits H) := by
  have hl : parityLength d n ≤ H := by unfold parityLength; omega
  have h := prefix_le m.a (constant m.b) m.α m.β false (parityLength d n)
    (SearchCost.bits_le hl (le_refl (bits H)))
  rw [constant_rank] at h
  exact h

theorem measuredPrefix_le (x : Input) (d : ℕ) (e o : Model) {n H : ℕ} (hn : n ≤ H) :
    1 + (measuredPrefix x d e o n).2 ≤ prefixBudget d (rank e.a) (rank o.a) (bits H) :=
  Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add (min_le_right _ _) (model_bound e d hn)) (model_bound o (d+1) hn)) _

def measuredSearch (x : Input) (d : ℕ) (e o : Model) (H : ℕ) : Option ℕ × ℕ :=
  let q := measuredPrefix x d e o
  let ask := fun n => (q n).1
  (first ask H, ((queries ask H).map fun n => 1 + (q n).2).sum)

theorem measuredSearch_eq (x : Input) (d : ℕ) (e o : Model) (H : ℕ) :
    (measuredSearch x d e o H).1 = search x.seq d e o H :=
  congrArg (fun ask => first ask H) (funext (measuredPrefix_eq x d e o))

private theorem sum_bound (f : ℕ → ℕ) (s : List ℕ) (k : ℕ)
    (h : ∀ n ∈ s, f n ≤ k) : (s.map f).sum ≤ s.length * k := by
  induction s with
  | nil => simp
  | cons n s ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)))
      (h _ (List.mem_cons_self ..))

/-- An explicit polynomial involving the transient, the two ranks and the bit
length of the original horizon. This includes the outer adaptive search. -/
def parityBudget (d A B t : ℕ) :=
  t * d + 885 * (A+1)^2 * 2^4 * (t+1)^3 + 885 * (B+1)^2 * 2^4 * (t+1)^3

theorem measuredSearch_le (x : Input) (d : ℕ) (e o : Model) (H : ℕ) :
    (measuredSearch x d e o H).2 ≤ parityBudget d (rank e.a) (rank o.a) (bits H) := by
  let ask := fun n => (measuredPrefix x d e o n).1
  let f := fun n => 1 + (measuredPrefix x d e o n).2
  let t := bits H
  let a := rank e.a
  let b := rank o.a
  change ((queries ask H).map f).sum ≤ parityBudget d a b t
  calc
    _ ≤ (queries ask H).length * prefixBudget d a b t :=
      sum_bound _ _ _ (fun n hn => measuredPrefix_le x d e o (query_in_range hn).2)
    _ ≤ t * prefixBudget d a b t := Nat.mul_le_mul_right _ (queries_length_le _ _)
    _ ≤ t*d + firstBound a 1 t + firstBound b 1 t := by
      unfold prefixBudget firstBound
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (firstBound_le a 1 t) _)
      (firstBound_le b 1 t)

/-- Combined finite correctness and query complexity for the rational sequence. -/
theorem measuredSearch_spec {x : Input} {d : ℕ} {e o : Model}
    (hr : Represents x.seq d e o) (H : ℕ) :
    let r := measuredSearch x d e o H
    (match r.1 with
      | none => ∀ i < H, 0 ≤ x.seq i
      | some i => i < H ∧ x.seq i < 0 ∧ ∀ j < i, 0 ≤ x.seq j) ∧
    r.2 ≤ parityBudget d (rank e.a) (rank o.a) (bits H) := by
  refine ⟨?_, measuredSearch_le x d e o H⟩
  rw [measuredSearch_eq]
  exact search_spec hr H

/-- With certified parity cutoffs, the same measured run answers the unbounded
question. The charge is still for the finite trace only. -/
theorem measuredCertified_spec {x : Input} {d K₀ K₁ : ℕ} {e o : Model}
    (hr : Represents x.seq d e o) (he : Certified e K₀) (ho : Certified o K₁) :
    let H := horizon d K₀ K₁
    let r := measuredSearch x d e o H
    (match r.1 with
      | none => ∀ i, 0 ≤ x.seq i
      | some i => i < H ∧ x.seq i < 0 ∧ ∀ j < i, 0 ≤ x.seq j) ∧
    r.2 ≤ parityBudget d (rank e.a) (rank o.a) (bits H) := by
  refine ⟨?_, measuredSearch_le x d e o _⟩
  rw [measuredSearch_eq]
  exact certified_first hr he ho

end Recurrence.Complexity
