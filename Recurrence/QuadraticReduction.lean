import Recurrence.IndexBound
import Recurrence.QuadraticWriter

/-!
# A concrete quadratic-time many-one reduction

The target OrdinaryPrefix4 checks just the requested positions. In
particular an empty prefix succeeds on every well-formed input of
order at most four. Prefix4 retains its original spectral filter.
The two targets agree on the image of the reduction.
-/
namespace Recurrence.Complexity
open Effective

def OrdinaryPrefix4 (w : Word) : Prop :=
  ∃ (H : ℕ) (x : Input), decodeHorizon4 w = some (H,x) ∧ ∀ i < H, 0 ≤ x.seq i

theorem ordinaryPrefix4_iff (w : Word) (H : ℕ) :
    OrdinaryPrefix4 (Input.natCode H ++ w) ↔
    ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4 ∧ ∀ i < H, 0 ≤ x.seq i := by
  constructor
  · rintro ⟨K,x,h,hp⟩
    obtain ⟨hw,hd⟩ := decodeHorizon4_iff.mp h
    obtain ⟨rfl,hw'⟩ := Input.natCode_cancel hw
    exact ⟨x,hw'.symm,hd,hp⟩
  · rintro ⟨x,rfl,hd,hp⟩
    exact ⟨H,x,decodeHorizon4_iff.mpr ⟨rfl,hd⟩,hp⟩

theorem Prefix4.ordinary {w : Word} (h : Prefix4 w) : OrdinaryPrefix4 w := by
  obtain ⟨H,x,hd,_,hp⟩ := h
  exact ⟨H,x,hd,hp⟩

def boundedWord (C : ℕ) (w : Word) :=
  Input.natCode (QuadraticWriter.bound C w.length) ++ w

theorem bounded_correct {C : ℕ} (h : IndexBound4 C) (w : Word) :
    (Positive4 w ↔ OrdinaryPrefix4 (boundedWord C w)) ∧
    (Positive4 w ↔ Prefix4 (boundedWord C w)) := by
  have hp : Positive4 w → Prefix4 (boundedWord C w) := fun hx => hx.prefix _
  have ho : OrdinaryPrefix4 (boundedWord C w) → Positive4 w := by
    intro hv
    obtain ⟨x,rfl,hd,hx⟩ := (ordinaryPrefix4_iff _ _).mp hv
    refine (positive4_encode x).mpr ⟨hd,fun n => ?_⟩
    by_contra! hn
    obtain ⟨i,hi,hi'⟩ := h x hd ⟨n,hn⟩
    have hle : 2^(C*(x.encode.length+1)^2) ≤ QuadraticWriter.bound C x.encode.length :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    exact (hx i (hi.trans_le hle)).not_gt hi'
  exact ⟨⟨fun hx => (hp hx).ordinary, ho⟩, ⟨hp, fun hx => ho hx.ordinary⟩⟩

/-- The control table is fixed before quantifying over words. It works
for every oracle and returns the reduced word with clean scratch tapes. -/
def QuadraticReduction4 (C : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Machine Q), ∀ (O : Word → Prop) (w : Word),
    ∃ t ≤ (2*C+9)*(w.length+2)^2,
      Runs O M M.start (Tapes.start w) t true (Tapes.start (boundedWord C w)) ∧
      (Positive4 w ↔ OrdinaryPrefix4 (boundedWord C w)) ∧
      (Positive4 w ↔ Prefix4 (boundedWord C w))

theorem quadratic_reduction_of_bound {C : ℕ} (h : IndexBound4 C) : QuadraticReduction4 C := by
  refine ⟨_,inferInstance,QuadraticWriter.machine C, fun O w => ?_⟩
  exact ⟨_,QuadraticWriter.time_le C _,QuadraticWriter.machine_exact O C w,bounded_correct h w⟩

theorem of_bounded_solver (C : ℕ) {L : Word → Prop}
    (he : ∀ w, Positive4 w ↔ L (boundedWord C w)) (hp : InPPosSLP L) :
    OrderFourPositivityInPPosSLP := by
  obtain ⟨R,hR,B,j,hb⟩ := hp
  let A := QuadraticWriter.machine C
  refine ⟨((HorizonMachine.Start ⊕ Unary.State) ⊕ QuadraticWriter.Finish C) ⊕ R,
    inferInstance,A.chain B,chainDegree (QuadraticWriter.degree C) j,fun w => ?_⟩
  obtain ⟨n,ht,hr⟩ := QuadraticWriter.machine_runs posOracle C w
  obtain ⟨m,c,out,gr,gt,gs⟩ := hb (boundedWord C w)
  exact ⟨_,_,_,Machine.chain_accept hr gr,chain_time ht hr.input_length gt,gs.trans (he w).symm⟩

end Recurrence.Complexity
