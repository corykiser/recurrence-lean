import Recurrence.Input
import Recurrence.Machine
import Recurrence.OracleBits
import Recurrence.Finite
import Recurrence.Parametric
import Recurrence.FirstIndex
import Recurrence.SearchCost

/-!
# The finite algebraic search problems on bit strings

The three function problems are parameterized by a binary horizon and dense
data of unrestricted degree and length. A valid input carries mathematical
proofs of its promises. Only the finite data are encoded. The specification
requires polynomial running time on all words and exact output on promised
words. The final proposition is an open target.

The two reference searches below establish existence and uniqueness of the
specified output. Neither is used as a unit-time step of the bit machine.
-/

namespace Recurrence.Complexity
namespace Algebraic

open RealModes Polynomial

/-- Dense coefficients in increasing degree, including any internal zeros. -/
noncomputable def dense {K : Type} [CommRing K] (cs : List K) : Polynomial K :=
  cs.foldr (fun c p => C c + X * p) 0

def IsolatedRoot (cs : List ℤ) (lo hi : ℚ) (z : ℝ) : Prop :=
  (lo : ℝ) < z ∧ z < (hi : ℝ) ∧ (dense cs).eval₂ (Int.castRingHom ℝ) z = 0

/-- Squarefreeness over the rationals rules out nonconstant square divisors. -/
def SquarefreeOverQ (cs : List ℤ) : Prop :=
  ∀ p : Polynomial ℚ, p * p ∣ (dense cs).map (Int.castRingHom ℚ) → IsUnit p

/-- A squarefree integer polynomial with one real root in an open interval. -/
structure Coord where
  coeffs : List ℤ
  lo : ℚ
  hi : ℚ
  squarefree : SquarefreeOverQ coeffs
  isolated : ∃! z, IsolatedRoot coeffs lo hi z

noncomputable def Coord.val (c : Coord) : ℝ := c.isolated.exists.choose

theorem Coord.val_iff (c : Coord) (x : ℝ) :
    c.val = x ↔ IsolatedRoot c.coeffs c.lo c.hi x := by
  have h : IsolatedRoot c.coeffs c.lo c.hi c.val := c.isolated.exists.choose_spec
  exact ⟨fun e => e ▸ h, fun hx => c.isolated.unique h hx⟩

structure Term where
  base : Coord
  pos : 0 < base.val
  coeffs : List Coord

noncomputable def Term.mode (m : Term) : Mode :=
  ⟨m.base.val, m.pos, dense (m.coeffs.map Coord.val)⟩

structure Phase where
  re : Coord
  im : Coord
  unit : ‖(⟨re.val, im.val⟩ : ℂ)‖ = 1

noncomputable def Phase.val (p : Phase) : ℂ := ⟨p.re.val, p.im.val⟩

structure Instance where
  a : List Term
  b : List Term
  η : Phase
  ζ : Phase
  H : ℕ

noncomputable def Instance.value (x : Instance) (i : ℕ) : ℝ :=
  evaluate (x.a.map Term.mode) i -
    evaluate (x.b.map Term.mode) i * (x.η.val * (x.ζ.val ^ i)⁻¹).re

/-! ## Binary serialization -/

def PrefixFree {α : Type} (code : α → Word) : Prop :=
  ∀ ⦃x y : α⦄ ⦃u v : Word⦄, code x ++ u = code y ++ v → x = y ∧ u = v

/-- The sign is true exactly for negative integers. -/
def intCode (z : ℤ) : Word := decide (z < 0) :: Input.natCode z.natAbs

private theorem intCode_free : PrefixFree intCode := by
  intro x y u v h
  simp only [intCode, List.cons_append, List.cons.injEq] at h
  obtain ⟨he, ht⟩ := Input.natCode_cancel h.2
  have hs : x < 0 ↔ y < 0 := by
    apply Iff.of_eq
    simpa only [decide_eq_true_eq] using congrArg (fun b : Bool => b = true) h.1
  exact ⟨by omega, ht⟩

/-- A continuation bit for every element, followed by a zero terminator. -/
def listCode {α : Type} (code : α → Word) : List α → Word
  | [] => [false]
  | a :: as => true :: (code a ++ listCode code as)

private theorem listCode_free {α : Type} {code : α → Word} (hf : PrefixFree code) :
    PrefixFree (listCode code) := by
  intro x y u v h
  induction x generalizing y with
  | nil => cases y <;> simp_all [listCode]
  | cons x xs ih =>
    cases y with
    | nil => simp [listCode] at h
    | cons y ys =>
      simp only [listCode, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, ht⟩ := hf h
      obtain ⟨rfl, rfl⟩ := ih ht
      exact ⟨rfl, rfl⟩

def Coord.encode (c : Coord) : Word :=
  listCode intCode c.coeffs ++ Input.ratCode c.lo ++ Input.ratCode c.hi

theorem Coord.encode_free : PrefixFree Coord.encode := by
  rintro ⟨c,l,h,_,_⟩ ⟨d,s,t,_,_⟩ u v eq
  simp only [encode, List.append_assoc] at eq
  obtain ⟨rfl, e₁⟩ := listCode_free intCode_free eq
  obtain ⟨rfl, e₂⟩ := Input.ratCode_cancel e₁
  obtain ⟨rfl, rfl⟩ := Input.ratCode_cancel e₂
  exact ⟨rfl, rfl⟩

def Term.encode (m : Term) : Word :=
  m.base.encode ++ listCode Coord.encode m.coeffs

theorem Term.encode_free : PrefixFree Term.encode := by
  rintro ⟨b,_,c⟩ ⟨d,_,e⟩ u v eq
  simp only [encode, List.append_assoc] at eq
  obtain ⟨rfl, e₁⟩ := Coord.encode_free eq
  obtain ⟨rfl, rfl⟩ := listCode_free Coord.encode_free e₁
  exact ⟨rfl, rfl⟩

def Phase.encode (p : Phase) : Word := p.re.encode ++ p.im.encode

theorem Phase.encode_free : PrefixFree Phase.encode := by
  rintro ⟨a,b,_⟩ ⟨c,d,_⟩ u v eq
  simp only [encode, List.append_assoc] at eq
  obtain ⟨rfl, e₁⟩ := Coord.encode_free eq
  obtain ⟨rfl, rfl⟩ := Coord.encode_free e₁
  exact ⟨rfl, rfl⟩

def Instance.encode (x : Instance) : Word :=
  listCode Term.encode x.a ++ listCode Term.encode x.b ++
    x.η.encode ++ x.ζ.encode ++ Input.natCode x.H

theorem Instance.encode_free : PrefixFree Instance.encode := by
  rintro ⟨a,b,p,q,H⟩ ⟨c,d,r,s,K⟩ u v eq
  simp only [encode, List.append_assoc] at eq
  obtain ⟨rfl, e₁⟩ := listCode_free Term.encode_free eq
  obtain ⟨rfl, e₂⟩ := listCode_free Term.encode_free e₁
  obtain ⟨rfl, e₃⟩ := Phase.encode_free e₂
  obtain ⟨rfl, e₄⟩ := Phase.encode_free e₃
  obtain ⟨rfl, rfl⟩ := Input.natCode_cancel e₄
  exact ⟨rfl, rfl⟩

theorem Instance.encode_injective : Function.Injective Instance.encode := by
  intro x y h
  exact (encode_free (u := []) (v := []) (by rw [h])).1

def Valid (w : Word) : Prop := ∃ x : Instance, x.encode = w

/-! ## Exact semantics and the function complexity target -/

/-- `first false` is strict, `first true` permits zero. Ties always go to the least index. -/
inductive Task where
  | first (weak : Bool)
  | argmin

def Eligible (x : Instance) (task : Task) (i : ℕ) : Prop :=
  match task with
  | .first weak => Records.Hit weak (x.value i)
  | .argmin => Parametric.Minimizes x.value x.H i

def Correct (x : Instance) (task : Task) : Option ℕ → Prop
  | none => ∀ i < x.H, ¬ Eligible x task i
  | some i => i < x.H ∧ Eligible x task i ∧ ∀ j < i, ¬ Eligible x task j

theorem Correct.unique {x : Instance} {task : Task} {r s : Option ℕ}
    (hr : Correct x task r) (hs : Correct x task s) : r = s := by
  cases r with
  | none =>
    cases s with
    | none => rfl
    | some j => exact (hr j hs.1 hs.2.1).elim
  | some i =>
    cases s with
    | none => exact (hs i hr.1 hr.2.1).elim
    | some j =>
      rcases lt_trichotomy i j with h | h | h
      · exact (hs.2.2 i h hr.2.1).elim
      · rw [h]
      · exact (hr.2.2 j h hs.2.1).elim

/-- Mathematical reference answer. The minimum branch uses a linear-depth scan. -/
noncomputable def reference (x : Instance) : Task → Option ℕ
  | .first weak => Finite.first (x.a.map Term.mode) (x.b.map Term.mode)
      (Tail.turns x.ζ.val) (Tail.turns x.η.val) weak x.H
  | .argmin => Parametric.argmin (Parametric.scan x.value)
      (Parametric.strictScan x.value x.H) x.H

theorem reference_correct (x : Instance) (task : Task) :
    Correct x task (reference x task) := by
  cases task with
  | first weak =>
    have h := Finite.first_unit (x.a.map Term.mode) (x.b.map Term.mode)
      (η := x.η.val) (ζ := x.ζ.val) x.η.unit x.ζ.unit weak x.H
    dsimp only at h
    rw [reference]
    cases e : Finite.first _ _ _ _ _ _ <;> rw [e] at h <;> exact h
  | argmin =>
    rw [reference]
    by_cases h : x.H = 0
    · rw [(Parametric.argmin_eq_none_iff (Parametric.scan_spec x.value x.H)
        (Parametric.strictScan_spec x.value x.H)).mpr h]
      intro i hi
      omega
    obtain ⟨i, hi, eq, hmin, he⟩ := Parametric.scan_argmin x.value (Nat.pos_of_ne_zero h)
    rw [eq]
    exact ⟨hi, hmin, fun j hj hm => (he j hj).not_ge (hm i hi)⟩

theorem correct_iff (x : Instance) (task : Task) (r : Option ℕ) :
    Correct x task r ↔ r = reference x task :=
  ⟨fun h => h.unique (reference_correct x task), fun e => e.symm ▸ reference_correct x task⟩

theorem argmin_none_iff (x : Instance) : Correct x .argmin none ↔ x.H = 0 := by
  rw [correct_iff, eq_comm, reference]
  exact Parametric.argmin_eq_none_iff (Parametric.scan_spec x.value x.H)
    (Parametric.strictScan_spec x.value x.H)

/-- Each task admits a single finite machine with polynomial running time on all
words. On a valid input the first stack must contain the requested binary output.
The decision bit marks an empty answer. -/
def InFPPosSLP (task : Task) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Machine Q) (k : ℕ), ∀ w : Word,
    ∃ n b out, Runs posOracle M M.start (Tapes.start w) n b out ∧
      n ≤ (w.length + 2)^k ∧
      ∀ x : Instance, x.encode = w → ∃ r : Option ℕ,
        Correct x task r ∧ out.input = indexWord r ∧ (b = true ↔ r = none)

/-! ## Predicate charges in terms of the serialized input

The following estimate counts only the tests specified in `SearchCost`.
The construction of the covers and the bit complexity of the algebraic
comparisons are outside this estimate.
-/

private theorem dense_degree (cs : List ℝ) : (dense cs).natDegree ≤ cs.length := by
  induction cs with
  | nil => exact natDegree_zero.le
  | cons c cs ih =>
    change (C c + X * dense cs).natDegree ≤ cs.length + 1
    apply (natDegree_add_le _ _).trans
    refine max_le (by simp) (natDegree_mul_le.trans ?_)
    rw [natDegree_X]
    omega

private theorem listCode_length {α : Type} (f : α → Word) (xs : List α) :
    xs.length ≤ (listCode f xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [listCode, List.length_cons, List.length_append]
    omega

theorem rank_le_length (ms : List Term) :
    rank (ms.map Term.mode) ≤ (listCode Term.encode ms).length := by
  induction ms with
  | nil => simp [rank]
  | cons m ms ih =>
    have hd := dense_degree (m.coeffs.map Coord.val)
    rw [List.length_map] at hd
    have hl := listCode_length Coord.encode m.coeffs
    change (dense (m.coeffs.map Coord.val)).natDegree + 1 + rank (ms.map Term.mode) ≤ _
    simp only [listCode, Term.encode, List.length_cons, List.length_append]
    omega

theorem Instance.parameters_le_length (x : Instance) :
    rank (x.a.map Term.mode) + rank (x.b.map Term.mode) + Bisect.bits x.H ≤
      x.encode.length := by
  have ha := rank_le_length x.a
  have hb := rank_le_length x.b
  have hh := Bisect.bits_le_of_lt_two_pow (lt_pow_bits x.H)
  simp only [encode, List.length_append, Input.natCode_length]
  omega

/-- Both first-index tasks have polynomially many charged tests in the
actual input length. The result is the same as the reference search. -/
theorem measuredFirst_binary (x : Instance) (weak : Bool) :
    let r := SearchCost.measuredFirst (x.a.map Term.mode) (x.b.map Term.mode)
      (Tail.turns x.ζ.val) (Tail.turns x.η.val) weak x.H
    r.1 = reference x (.first weak) ∧ Correct x (.first weak) r.1 ∧
      r.2 ≤ 885 * (x.encode.length + 1)^9 := by
  dsimp only
  rw [SearchCost.measuredFirst_eq]
  refine ⟨rfl, reference_correct x (.first weak), ?_⟩
  apply (SearchCost.firstCost_polynomial _ _ _ _ _ _).trans
  have h := x.parameters_le_length
  calc
    _ ≤ 885 * (x.encode.length + 1)^2 * (x.encode.length + 1)^4 *
        (x.encode.length + 1)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

end Algebraic

/-- Open bit-complexity claim for all three finite algebraic search problems. -/
def AlgebraicSearchInFPPosSLP : Prop := ∀ task : Algebraic.Task, Algebraic.InFPPosSLP task

end Recurrence.Complexity
