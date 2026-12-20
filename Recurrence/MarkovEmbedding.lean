import Recurrence.MatrixDynamicsMarkov
import Recurrence.CosineSample

/-!
# A four-state doubly stochastic realization of the cosine sample

The lift embeds triples as vectors whose coordinates sum to zero.
The common component of each transition row vanishes on that subspace,
leaving a scaled companion shift. Every transition probability lies
between one eighth and three eighths.
-/

namespace Recurrence.MatrixDynamics.Markov
open Matrix CosineBarrier

def row (p q r : ℚ) : Vec 4 :=
  let b := (1 - (1/64 : ℚ) * (p+q+r))/4
  ![b + (1/64)*p, b + (1/64)*q, b + (1/64)*r, b]

def transition (a : ℚ) : Mat 4 4 :=
  let c := 2*a+1
  Matrix.of ![row 0 1 0, row 0 0 1, row 1 (-c) c, row (-1) (c-1) (-1-c)]

def lift (u v w : ℚ) : Vec 4 := ![u,v,w,-u-v-w]

def reward (a : ℚ) (q : ℕ) : Vec 4 :=
  lift (start a q 0) (start a q 1) (start a q 2)

theorem entry_bounds (a : ℚ) (ha : -1 ≤ a) (ha' : a ≤ 1) (i j : Fin 4) :
    1/8 ≤ transition a i j ∧ transition a i j ≤ 3/8 := by
  fin_cases i <;> fin_cases j <;> norm_num [transition, row] <;>
    constructor <;> linarith

theorem row_sum (a : ℚ) (i : Fin 4) : ∑ j, transition a i j = 1 := by
  fin_cases i <;> norm_num [transition, row, Fin.sum_univ_succ] <;> ring

theorem column_sum (a : ℚ) (j : Fin 4) : ∑ i, transition a i j = 1 := by
  fin_cases j <;> norm_num [transition, row, Fin.sum_univ_succ] <;> ring

def embedding (a : ℚ) (ha : -1 ≤ a) (ha' : a ≤ 1) : Chain 4 where
  transition := transition a
  nonneg := fun i j => le_trans (by norm_num) (entry_bounds a ha ha' i j).1
  row_sum := row_sum a

theorem transition_lift (a u v w : ℚ) :
    transition a *ᵥ lift u v w =
      (1/64 : ℚ) • lift v w (u - (2*a+1)*v + (2*a+1)*w) := by
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ,
    transition, row, lift] <;> ring

private theorem sample_step (a : ℚ) (q n : ℕ) :
    (sample a q).seq (n+3) = (sample a q).seq n - (2*a+1)*(sample a q).seq (n+1) +
      (2*a+1)*(sample a q).seq (n+2) := by
  have h := (sample a q).solves n
  change (sample a q).seq (n+3) = ∑ i : Fin 3,
    (RotationBarrier.rule a).coeffs i * (sample a q).seq (n+i.val) at h
  rw [h]
  change (∑ i : Fin 3, (if i.val = 0 then (1:ℚ) else if i.val = 1 then
    -(2*a+1) else 2*a+1) * (sample a q).seq (n+i.val)) = _
  norm_num [Fin.sum_univ_succ]
  ring

theorem transition_power (a : ℚ) (q n : ℕ) :
    transition a ^ n *ᵥ reward a q =
      (1/64 : ℚ)^n • lift ((sample a q).seq n) ((sample a q).seq (n+1))
        ((sample a q).seq (n+2)) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mulVec, pow_zero, one_smul]
    have h (i : Fin 3) : (sample a q).seq i.val = start a q i :=
      (sample a q).seq_init i
    unfold reward
    rw [← h 0, ← h 1, ← h 2]
    rfl
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, transition_lift,
      ← sample_step, smul_smul, pow_succ]

theorem embedding_expected (a : ℚ) (q : ℕ) (ha : -1 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    expected (embedding a ha ha') (point 0) (reward a q) n =
      (1/64 : ℚ)^n * (sample a q).seq n := by
  rw [expected, stateLaw, ← dotProduct_mulVec]
  change (point (0 : Fin 4)).mass ⬝ᵥ (transition a ^ n *ᵥ reward a q) = _
  rw [transition_power]
  simp [point, dotProduct, lift]

end Recurrence.MatrixDynamics.Markov
