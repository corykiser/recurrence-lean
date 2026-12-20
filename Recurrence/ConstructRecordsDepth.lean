import Recurrence.Bisect

/-!
# Adaptive decision depth

A decision tree has a fixed leaf value or reads one query and selects the
branch corresponding to its answer. The depth bounds queries along *each*
path. All computation between queries is free in this model. A decision
tree depth bound alone says nothing about constructing or storing the tree.
-/

namespace Recurrence

variable {Q O A X Y : Type}

/-- A depth certificate for a function of an oracle, relative to the allowed
family of individual reads. No other oracle access is available at a leaf. -/
inductive Depth (read : Q → O → A) : (O → X) → Nat → Prop
  | pure (x : X) : Depth read (fun _ => x) 0
  | ask (q : Q) {g : A → O → X} {k : Nat} (h : ∀ a, Depth read (g a) k) :
      Depth read (fun o => g (read q o) o) (k+1)
  | le {f : O → X} {k l : Nat} (h : Depth read f k) (hle : k ≤ l) : Depth read f l

namespace Depth

variable {read : Q → O → A} {k l : Nat} {f : O → X}

theorem call (q : Q) : Depth read (read q) 1 :=
  ask (g := fun a _ => a) q fun a => pure a

theorem bind {g : X → O → Y} (h : Depth read f k) (hg : ∀ x, Depth read (g x) l) :
    Depth read (fun o => g (f o) o) (k+l) := by
  induction h with
  | pure x => rw [Nat.zero_add]; exact hg x
  | @ask q t k _ ih =>
    rw [Nat.succ_add]
    exact ask (g := fun a o => g (t a o) o) q ih
  | le _ hl ih => exact ih.le (Nat.add_le_add_right hl _)

theorem map (h : Depth read f k) (g : X → Y) :
    Depth read (fun o => g (f o)) k :=
  h.bind (g := fun x _ => g x) (l := 0) fun _ => pure _

theorem pair {g : O → Y} (h : Depth read f k) (hg : Depth read g l) :
    Depth read (fun o => (f o, g o)) (k+l) :=
  h.bind (g := fun x o => (x,g o)) fun x => hg.map (Prod.mk x)

theorem branch {t u : O → X} {p : O → Bool} (hp : Depth read p k)
    (ht : Depth read t l) (hu : Depth read u l) :
    Depth read (fun o => if p o then t o else u o) (k+l) :=
  hp.bind (g := fun b o => if b then t o else u o) (by
    intro b
    cases b
    · exact hu
    · exact ht)

variable {test : O → Nat → Bool} {N : Nat}

/-- The inner queries may be adaptive algorithms in their own right. -/
theorem run (hf : ∀ i, 0 < i → i ≤ N → Depth read (fun o => test o i) l)
    (lo hi d : Nat) (hh : hi ≤ N) :
    Depth read (fun o => Bisect.run (test o) lo hi d) (d*l) := by
  induction d generalizing lo hi with
  | zero => rw [Nat.zero_mul]; exact pure _
  | succ d ih =>
    rw [Nat.succ_mul, Nat.add_comm (d*l)]
    by_cases h : lo < hi
    · let mid := (lo+hi)/2
      have ha := hf (mid+1) (Nat.succ_pos _) (by dsimp [mid]; omega)
      have hb := ih lo mid (by dsimp [mid]; omega)
      have hc := ih (mid+1) hi hh
      have hd := (ha.branch hb hc).map (fun z => (z.1,(mid+1)::z.2))
      simp only [Bisect.run, ite_eq_left h]
      exact hd
    · simp only [Bisect.run, ite_eq_right h]
      exact (pure _).le (Nat.zero_le _)

theorem first (hf : ∀ i, 0 < i → i ≤ N → Depth read (fun o => test o i) l) :
    Depth read (fun o => Bisect.first (test o) N) (Bisect.bits N * l) :=
  (run hf 0 N (Bisect.bits N) (Nat.le_refl _)).map fun z =>
    if z.1 < N then some z.1 else none

/-- Replace each original oracle query by a bounded strategy relative to
another oracle. The two adaptive depth bounds multiply. -/
theorem subst {Q' O' A' : Type} {read' : Q' → O' → A'}
    (h : Depth read f k) (g : O' → O)
    (hg : ∀ q, Depth read' (fun o => read q (g o)) l) :
    Depth read' (fun o => f (g o)) (k*l) := by
  induction h with
  | pure x => rw [Nat.zero_mul]; exact pure x
  | @ask q t k _ ih =>
    rw [Nat.succ_mul k, Nat.add_comm (k*l)]
    exact (hg q).bind (g := fun a o => t a (g o)) ih
  | le _ hl ih => exact ih.le (Nat.mul_le_mul_right _ hl)

end Depth
end Recurrence
