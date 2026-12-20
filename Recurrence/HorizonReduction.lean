import Recurrence.HorizonMachine
import Recurrence.Parser
import Recurrence.Corollary
import Recurrence.TermCircuit

/-!
# From the order-four decision problem to a bounded search

The word produced by the reduction depends only on the original word and
its length. The horizon comes first, so even a malformed suffix stays
malformed. There is no spectral filter in the writing machine.

Two routes are given below. One uses a bound on first violations for the
admitted spectra. The other uses an ultimate-positivity decision procedure
and a uniform stabilization bound only on the yes instances of that test.
-/

namespace Recurrence.Complexity
open FromRecurrence

/-- A problem on *finite* inputs. Outside the admitted spectra it rejects.
Inside, it accepts exactly when all entries of the finite prefix are nonnegative. -/
def Prefix4 (w : Word) : Prop :=
  ∃ (H : ℕ) (x : Input), decodeHorizon4 w = some (H,x) ∧ Admissible x ∧
    ∀ i < H, 0 ≤ x.seq i

theorem prefix4_iff (w : Word) (H : ℕ) :
    Prefix4 (Input.natCode H ++ w) ↔
    ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4 ∧ Admissible x ∧ ∀ i < H, 0 ≤ x.seq i := by
  constructor
  · rintro ⟨K,x,h,ha,hp⟩
    obtain ⟨hw,hd⟩ := decodeHorizon4_iff.mp h
    obtain ⟨rfl,hw'⟩ := Input.natCode_cancel hw
    exact ⟨x,hw'.symm,hd,ha,hp⟩
  · rintro ⟨x,rfl,hd,ha,hp⟩
    exact ⟨H,x,decodeHorizon4_iff.mpr ⟨rfl,hd⟩,ha,hp⟩

theorem prefix4_query_iff (x : Input) (H : ℕ) :
    Prefix4 (Input.natCode H ++ x.encode) ↔
    x.E.order ≤ 4 ∧ Admissible x ∧ ∀ i < H, ¬posOracle (TermCircuit.query x i) := by
  simp only [prefix4_iff, TermCircuit.query_spec, not_lt]
  constructor
  · rintro ⟨y,he,h⟩
    exact Input.encode_injective he ▸ h
  · exact fun h => ⟨x,rfl,h⟩

/-- A precise link to the compressed search. It holds for every horizon. -/
theorem prefix4_compressed {x : Input} (hd : x.E.order ≤ 4) (ha : Admissible x) (H : ℕ) :
    ∃ e o : Model, Represents x.seq x.E.order e o ∧
      (Prefix4 (Input.natCode H ++ x.encode) ↔ search x.seq x.E.order e o H = none) := by
  rcases orderFour_search x.E x.seq hd x.solves with ⟨hn,hz,_⟩ | ⟨e,o,hr,_⟩
  · exact (ha.elim hn hz).elim
  refine ⟨e,o,hr,?_⟩
  rw [prefix4_query_iff, and_iff_right hd, and_iff_right ha]
  simp only [TermCircuit.query_spec, not_lt]
  have h := Bisect.first_eq_none_iff (P := fun i => x.seq i < 0) (H := H)
    (fun n _ => prefixTest_spec hr n)
  simpa only [search, not_lt] using h.symm

theorem Positive4.admissible {w : Word} (h : Positive4 w) :
    ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4 ∧ Admissible x ∧ ∀ i, 0 ≤ x.seq i := by
  obtain ⟨x,hx,hd,hp⟩ := h
  refine ⟨x,hx,hd,?_,hp⟩
  by_contra hn
  exact RejectReason.sound (.inr ⟨x,hx,hd,hn⟩) ⟨x,hx,hd,hp⟩

theorem Positive4.prefix {w : Word} (h : Positive4 w) (H : ℕ) :
    Prefix4 (Input.natCode H ++ w) := by
  obtain ⟨x,hx,hd,ha,hp⟩ := h.admissible
  exact (prefix4_iff _ _).mpr ⟨x,hx,hd,ha,fun i _ => hp i⟩

/-- The finite stage decides a language on *all* words, independently of
which horizon will be written in front of a recurrence. -/
def testAt (d : ℕ) (w : Word) :=
  Prefix4 (Input.natCode (HorizonMachine.bound d w.length) ++ w)

/-- Closure under the actual bit-level reduction, including all writing time. -/
theorem testAt_inP (d : ℕ) (hp : InPPosSLP Prefix4) : InPPosSLP (testAt d) := by
  obtain ⟨R,hR,B,j,hb⟩ := hp
  let A := HorizonMachine.machine d
  refine ⟨(HorizonMachine.Counter d ⊕ HorizonMachine.Finish) ⊕ R, inferInstance,
    A.chain B,chainDegree (HorizonMachine.degree d) j,fun w => ?_⟩
  obtain ⟨n,ht,hr⟩ := HorizonMachine.machine_runs posOracle d w
  obtain ⟨m,c,out,gr,gt,gs⟩ := hb (Input.natCode (HorizonMachine.bound d w.length) ++ w)
  exact ⟨_,_,_,Machine.chain_accept hr gr,chain_time ht hr.input_length gt,gs⟩

/-- Analytic input to the first route, without any reference to machines. -/
def ViolationBound4 : Prop :=
  ∃ j : ℕ, ∀ x : Input, x.E.order ≤ 4 → Admissible x →
    (∃ i, x.seq i < 0) → ∃ i < 2^((x.encode.length+2)^j), x.seq i < 0

theorem orderFour_of_prefix (hv : ViolationBound4) (hp : InPPosSLP Prefix4) :
    OrderFourPositivityInPPosSLP := by
  obtain ⟨j,hj⟩ := hv
  have eq : Positive4 = testAt j := by
    funext w
    apply propext
    refine ⟨fun h => h.prefix _,fun h => ?_⟩
    obtain ⟨x,rfl,hd,ha,hx⟩ := (prefix4_iff _ _).mp h
    refine ⟨x,rfl,hd,fun n => ?_⟩
    by_contra! hneg
    obtain ⟨i,hi,hn⟩ := hj x hd ha ⟨n,hneg⟩
    have hle := HorizonMachine.dominates (j := j) (d := j) Nat.lt_two_pow_self.le x.encode.length
    exact (hx i (hi.trans_le hle)).not_gt hn
  unfold OrderFourPositivityInPPosSLP
  rw [eq]
  exact testAt_inP j hp

/-- For the second route no bound on the time to the first negative term
of a sequence failing ultimate positivity is necessary. -/
def Ultimate4 (w : Word) : Prop :=
  ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4 ∧ ∃ N : ℕ, ∀ i ≥ N, 0 ≤ x.seq i

def Stabilization4 : Prop :=
  ∃ j : ℕ, ∀ x : Input, Ultimate4 x.encode → ∀ i ≥ 2^((x.encode.length+2)^j), 0 ≤ x.seq i

theorem orderFour_of_ultimate (hs : Stabilization4) (hu : FiltersInOracleP posOracle Ultimate4)
    (hp : InPPosSLP Prefix4) : OrderFourPositivityInPPosSLP := by
  obtain ⟨j,hj⟩ := hs
  have eq : Positive4 = fun w => Ultimate4 w ∧ testAt j w := by
    funext w
    apply propext
    constructor
    · intro h
      refine ⟨?_,h.prefix _⟩
      obtain ⟨x,hx,hd,hp'⟩ := h
      exact ⟨x,hx,hd,0,fun i _ => hp' i⟩
    · rintro ⟨hu',ht⟩
      obtain ⟨x,rfl,hd,_,hx⟩ := (prefix4_iff _ _).mp ht
      refine ⟨x,rfl,hd,fun i => ?_⟩
      rcases lt_or_ge i (HorizonMachine.bound j x.encode.length) with hi | hi
      · exact hx i hi
      · exact hj x hu' i ((HorizonMachine.dominates Nat.lt_two_pow_self.le _).trans hi)
  unfold OrderFourPositivityInPPosSLP
  rw [eq]
  exact hu.inter (testAt_inP j hp)

end Recurrence.Complexity
