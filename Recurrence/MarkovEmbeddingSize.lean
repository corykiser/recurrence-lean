import Recurrence.MarkovEmbedding
import Recurrence.CosineSize
import Mathlib.Tactic.FinCases

/-!
# Encoding size of the four-state realization

The dimensions are fixed. Count the sixteen transition entries and the
four reward entries using the canonical signed rational codes. Each code
is self-delimiting, so no length fields are needed between entries.
-/
namespace Recurrence.MatrixDynamics.Markov
open Complexity CosineBarrier
open RotationBarrier (SmallRat)

def dataBits (A : Mat 4 4) (v : Vec 4) : ℕ :=
  (∑ i, ∑ j, Input.ratBits (A i j)) + ∑ i, Input.ratBits (v i)

theorem dataBound (A : Mat 4 4) (v : Vec 4) :
    (∀ i j, Input.ratBits (A i j) ≤ dataBits A v) ∧
    (∀ i, Input.ratBits (v i) ≤ dataBits A v) := by
  constructor
  · intro i j
    unfold dataBits
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun t => Input.ratBits (A i t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · intro i
    unfold dataBits
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Finset.single_le_sum (f := fun t => Input.ratBits (v t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem zero : SmallRat 0 1 := by unfold SmallRat; decide
private theorem one : SmallRat 1 1 := by unfold SmallRat; decide
private theorem two : SmallRat 2 2 := by unfold SmallRat; decide
private theorem four : SmallRat 4 3 := by unfold SmallRat; decide
private theorem scale : SmallRat (1/64) 8 :=
  one.div (show SmallRat 64 7 by unfold SmallRat; decide)

private theorem row_size {p q r : ℚ} {i j k : ℕ}
    (hp : SmallRat p i) (hq : SmallRat q j) (hr : SmallRat r k) (t : Fin 4) :
    Input.ratBits (row p q r t) ≤ 8*(i+j+k+16) := by
  have hb := (one.sub (scale.mul ((hp.add hq).add hr))).div four
  fin_cases t
  · exact (hb.add (scale.mul hp)).code.trans (by omega)
  · exact (hb.add (scale.mul hq)).code.trans (by omega)
  · exact (hb.add (scale.mul hr)).code.trans (by omega)
  · exact hb.code.trans (by omega)

theorem transition_size (a : ℚ) (q : ℕ) (i j : Fin 4) :
    Input.ratBits (transition a i j) ≤ 8192 * paramBits a q := by
  have hc := (two.mul (SmallRat.init a)).add one
  unfold paramBits
  fin_cases i
  · exact (row_size zero one zero j).trans (by omega)
  · exact (row_size zero zero one j).trans (by omega)
  · exact (row_size one hc.neg hc j).trans (by omega)
  · exact (row_size one.neg (hc.sub one) (one.neg.sub hc) j).trans (by omega)

private theorem start_size (a : ℚ) (q : ℕ) :
    Input.ratBits (start a q 0) +
      (Input.ratBits (start a q 1) + Input.ratBits (start a q 2)) ≤
        1024 * paramBits a q := by
  have h := sample_size a q
  rw [Input.encode_length] at h
  refine le_trans ?_ h
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  change _ ≤ ((List.ofFn (start a q)).map Input.ratBits).sum
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  exact le_rfl

theorem reward_size (a : ℚ) (q : ℕ) (i : Fin 4) :
    Input.ratBits (reward a q i) ≤ 8192 * paramBits a q := by
  have h := start_size a q
  have hp : 1 ≤ paramBits a q := by unfold paramBits; omega
  fin_cases i
  · change Input.ratBits (start a q 0) ≤ _
    omega
  · change Input.ratBits (start a q 1) ≤ _
    omega
  · change Input.ratBits (start a q 2) ≤ _
    omega
  · have he := (((SmallRat.init (start a q 0)).neg.sub
        (SmallRat.init (start a q 1))).sub (SmallRat.init (start a q 2))).code
    exact he.trans (by omega)

/-- Both the transition table and the rewards together use a linear
number of bits in the input cosine and the binary exponent. -/
theorem embedding_size (a : ℚ) (q : ℕ) :
    dataBits (transition a) (reward a q) ≤ 163840 * paramBits a q := by
  unfold dataBits
  calc
    _ ≤ (∑ _i : Fin 4, ∑ _j : Fin 4, 8192 * paramBits a q) +
        ∑ _i : Fin 4, 8192 * paramBits a q := by
      apply Nat.add_le_add
      · exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
          (fun j _ => transition_size a q i j))
      · exact Finset.sum_le_sum (fun i _ => reward_size a q i)
    _ = _ := by simp; ring

end Recurrence.MatrixDynamics.Markov
