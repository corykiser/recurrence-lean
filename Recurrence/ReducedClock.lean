import Recurrence.ReducedForward
import Recurrence.ReducedBack
import Recurrence.ReducedWrapper

/-!
# Charging the paired-digit machine for every transition

A full round takes twelve transitions per column and two transitions to
change phase. The arithmetic progress measure is the sum of the two
remaining bit bounds. It decreases even when the stored digits have
leading zero padding, whose scanning cost is paid at the original width.
-/

namespace Recurrence.Complexity.Reduced
open ReducedBits ParserBits ParserMachine

variable (O : Word → Prop)

/-- One complete pass over both operands, up to the next scan or halt. -/
theorem round_moves (x y u v : Word) :
    let r := ReducedBits.run start x y
    let q := finish r.1
    Moves O machine machine.start ⟨frame x ++ u,[],frame y ++ v⟩
      (12 * max x.length y.length + 2) (after q) (outputs q r.2 u v) := by
  have h := forward O start x y [] u v
  rw [List.append_nil] at h
  have g := h.trans (backward O _ _ u v)
  rw [run_length, show ∀ k : ℕ, 6*k+1+(6*k+1) = 12*k+2 by intro; omega] at g
  exact g

/-- A stopping state decides the pair. A continuing state preserves the
decision and needs fewer bits in total to bound the two new values. -/
def RoundSpec (x y : Word) : Prop :=
  let h := ReducedBits.run start x y
  match finish h.1 with
  | .inl b => b = true ↔ Nat.Coprime (val x) (val y)
  | .inr m =>
    let a := xs m h.2
    let b := ys m h.2
    (Nat.Coprime (val a) (val b) ↔ Nat.Coprime (val x) (val y)) ∧
      max a.length b.length ≤ max x.length y.length ∧
      ∀ p q : ℕ, val x < 2^p → val y < 2^q →
        ∃ i j : ℕ, val a < 2^i ∧ val b < 2^j ∧ i+j < p+q

private theorem run_fuel (arith : ∀ x y, RoundSpec x y) (D fuel : ℕ)
    (x y u v : Word) (hD : max x.length y.length ≤ D)
    (p q : ℕ) (hx : val x < 2^p) (hy : val y < 2^q) (hs : p+q < fuel) :
    ∃ n b, Runs O machine machine.start ⟨frame x ++ u,[],frame y ++ v⟩ n b ⟨u,[],v⟩ ∧
      n ≤ (12*D+2)*fuel + 1 ∧ (b = true ↔ Nat.Coprime (val x) (val y)) := by
  induction fuel generalizing x y p q with
  | zero => omega
  | succ fuel ih =>
    have step := round_moves O x y u v
    have spec := arith x y
    unfold RoundSpec at spec
    dsimp only at step spec
    generalize finish (ReducedBits.run start x y).1 = choice at step spec
    rw [Nat.mul_succ]
    cases choice with
    | inl b =>
      refine ⟨_, b, step.finish (.done rfl), ?_, spec⟩
      omega
    | inr m =>
      obtain ⟨he, hw, drop⟩ := spec
      obtain ⟨i,j,hi,hj,hij⟩ := drop p q hx hy
      obtain ⟨n,b,hr,ht,hb⟩ := ih _ _ (hw.trans hD) i j hi hj (by omega)
      exact ⟨_,b,step.finish hr,by omega,hb.trans he⟩

private theorem pair_time (i j : ℕ) :
    (12*max i j+2)*(i+j+1)+1 ≤ 2^4*(i+j+1)^2 := by
  have h₁ : 12*max i j+2 ≤ 12*(i+j+1) := by omega
  have h₂ := Nat.mul_le_mul_right (i+j+1) h₁
  rw [Nat.mul_assoc, ← Nat.pow_two] at h₂
  have h₃ : 1 ≤ (i+j+1)^2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem checksPair_of_rounds (arith : ∀ x y, RoundSpec x y) : ChecksPair O machine 4 := by
  intro x y u v
  obtain ⟨n,b,hr,ht,hb⟩ := run_fuel O arith (max x.bits.length y.bits.length)
    (x.bits.length + y.bits.length + 1) x.bits y.bits u v le_rfl _ _
    (lt_pow x.bits) (lt_pow y.bits) (Nat.lt_succ_self _)
  rw [frame_bits, frame_bits] at hr
  rw [val_bits, val_bits] at hb
  exact ⟨n,b,hr,ht.trans (pair_time _ _),hb⟩

end Recurrence.Complexity.Reduced
