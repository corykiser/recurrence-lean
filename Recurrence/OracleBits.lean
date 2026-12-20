import Recurrence.Circuits

/-!
# PosSLP on binary words

The circuit is serialized output first. A zero bit ends the program. A one bit
introduces a three-bit opcode, followed for each binary gate by two addresses.
Each address of value i is i ones followed by a zero. Since scoped addresses
refer to earlier registers, the whole word has at most n² + 3n + 1 bits for n
gates. This bound measures the query tape, independently of gate values or the
time an oracle takes to decide positivity.
-/

namespace Recurrence.Complexity

open Circuits

private def putAddr : Nat → List Bool → List Bool
  | 0, w => false :: w
  | i+1, w => true :: putAddr i w

private def putGate : IntGate → List Bool → List Bool
  | .zero, w => false :: false :: false :: w
  | .one, w => false :: false :: true :: w
  | .add i j, w => false :: true :: false :: putAddr i (putAddr j w)
  | .sub i j, w => false :: true :: true :: putAddr i (putAddr j w)
  | .mul i j, w => true :: false :: false :: putAddr i (putAddr j w)

/-- Self-delimiting binary encoding of an integer straight-line program. -/
def encodeSLP : IntProg → List Bool
  | [] => [false]
  | g :: p => true :: putGate g (encodeSLP p)

private theorem putAddr_length (i : Nat) (w : List Bool) :
    (putAddr i w).length = w.length + i + 1 := by
  induction i with
  | zero => simp [putAddr]
  | succ i ih => simp only [putAddr, List.length_cons, ih]; omega

private theorem program_lt_bits (p : IntProg) : p.length < (encodeSLP p).length := by
  induction p with
  | nil => simp [encodeSLP]
  | cons g p ih =>
    cases g <;> simp only [encodeSLP, putGate, List.length_cons, putAddr_length] <;> omega

/-- Uniform upper bound on the bit length of an n-gate scoped program. -/
def slpBits (n : Nat) : Nat := n*n + 3*n + 1

theorem slpBits_mono {m n : Nat} (h : m ≤ n) : slpBits m ≤ slpBits n :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul_left 3 h)) 1

theorem encodeSLP_length {p : IntProg} (h : Scoped p) :
    (encodeSLP p).length ≤ slpBits p.length := by
  induction p with
  | nil => simp [encodeSLP, slpBits]
  | cons g p ih =>
    obtain ⟨hp, hg⟩ := h
    specialize ih hp
    cases g <;>
      simp only [encodeSLP, putGate, List.length_cons, putAddr_length, IntGate.valid,
        slpBits, Nat.succ_mul, Nat.mul_succ] at hg ih ⊢ <;> omega

private def readAddr : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: w => some (0, w)
  | true :: w => (readAddr w).map fun (i, rest) => (i+1, rest)

private theorem readAddr_put (i : Nat) (w : List Bool) :
    readAddr (putAddr i w) = some (i, w) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [putAddr, readAddr, ih]

private def readBinary (op : Nat → Nat → IntGate) (w : List Bool) :
    Option (IntGate × List Bool) := do
  let (i, v) ← readAddr w
  let (j, u) ← readAddr v
  pure (op i j, u)

private def readGate : List Bool → Option (IntGate × List Bool)
  | false :: false :: false :: w => some (.zero, w)
  | false :: false :: true :: w => some (.one, w)
  | false :: true :: false :: w => readBinary .add w
  | false :: true :: true :: w => readBinary .sub w
  | true :: false :: false :: w => readBinary .mul w
  | _ => none

private theorem readGate_put (g : IntGate) (w : List Bool) :
    readGate (putGate g w) = some (g, w) := by
  cases g <;> simp [putGate, readGate, readBinary, readAddr_put]

private theorem putAddr_append (i : Nat) (w t : List Bool) :
    putAddr i w ++ t = putAddr i (w ++ t) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [putAddr, List.cons_append, ih]

private theorem putGate_append (g : IntGate) (w t : List Bool) :
    putGate g w ++ t = putGate g (w ++ t) := by
  cases g <;> simp only [putGate, List.cons_append, putAddr_append]

/-- An arbitrary suffix cannot change the parsed program boundary. -/
theorem encodeSLP_prefix_free (p q : IntProg) (u v : List Bool) :
    encodeSLP p ++ u = encodeSLP q ++ v ↔ p = q ∧ u = v := by
  constructor
  · induction p generalizing q with
    | nil => cases q <;> simp [encodeSLP]
    | cons g p ih =>
      cases q with
      | nil => simp [encodeSLP]
      | cons f q =>
        simp only [encodeSLP, List.cons_append, List.cons.injEq, true_and, putGate_append]
        intro h
        have h' := congrArg readGate h
        simp only [readGate_put, Option.some.injEq, Prod.mk.injEq] at h'
        exact ⟨⟨h'.1, (ih q h'.2).1⟩, (ih q h'.2).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private def readProgram : Nat → List Bool → Option IntProg
  | 0, _ => none
  | _+1, [false] => some []
  | n+1, true :: w => do
    let (g, rest) ← readGate w
    let p ← readProgram n rest
    pure (g :: p)
  | _+1, _ => none

private theorem readProgram_encode (p : IntProg) (fuel : Nat) (hf : p.length < fuel) :
    readProgram fuel (encodeSLP p) = some p := by
  induction p generalizing fuel with
  | nil =>
    cases fuel
    · omega
    · rfl
  | cons g p ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [List.length_cons] at hf
      simp [encodeSLP, readProgram, readGate_put, ih n (by omega)]

/-- Recover the original program only if the whole word is its canonical encoding. -/
def decodeSLP (w : List Bool) : Option IntProg := do
  let p ← readProgram w.length w
  if encodeSLP p = w then some p else none

theorem decodeSLP_encode (p : IntProg) : decodeSLP (encodeSLP p) = some p := by
  simp [decodeSLP, readProgram_encode p _ (program_lt_bits p)]

theorem encodeSLP_injective : Function.Injective encodeSLP := by
  intro p q h
  simpa only [decodeSLP_encode, Option.some.injEq] using congrArg decodeSLP h

theorem decodeSLP_iff {w : List Bool} {p : IntProg} :
    decodeSLP w = some p ↔ encodeSLP p = w := by
  constructor
  · unfold decodeSLP
    cases readProgram w.length w with
    | none => simp
    | some q =>
      by_cases h : encodeSLP q = w
      · simp [h]
        rintro rfl
        exact h
      · simp [h]
  · rintro rfl
    exact decodeSLP_encode p

/-- The oracle language contains exactly encodings of accepted PosSLP programs. -/
def posOracle (w : List Bool) : Prop :=
  ∃ p, encodeSLP p = w ∧ PosSLP p

theorem posOracle_encode (p : IntProg) : posOracle (encodeSLP p) ↔ PosSLP p := by
  constructor
  · rintro ⟨q, he, hq⟩
    exact encodeSLP_injective he ▸ hq
  · exact fun h => ⟨p, rfl, h⟩

theorem posOracle_malformed {w : List Bool} (h : decodeSLP w = none) :
    ¬posOracle w := by
  rintro ⟨p, rfl, _⟩
  rw [decodeSLP_encode] at h
  contradiction

theorem posOracle_unscoped {p : IntProg} (h : ¬Scoped p) :
    ¬posOracle (encodeSLP p) :=
  fun yes => h ((posOracle_encode p).mp yes).1

theorem posOracle_compile {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    posOracle (encodeSLP (compile p)) ↔ 0 < evalRat p 0 :=
  (posOracle_encode _).trans (compile_correct h ne)

theorem encodeSLP_compile_length {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    (encodeSLP (compile p)).length ≤ slpBits (4*p.length + 1) := by
  simpa only [compile_length] using encodeSLP_length (compile_scoped h ne)

theorem posOracle_compileNeg {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    posOracle (encodeSLP (compileNeg p)) ↔ evalRat p 0 < 0 :=
  (posOracle_encode _).trans (compileNeg_correct h ne)

theorem encodeSLP_compileNeg_length {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    (encodeSLP (compileNeg p)).length ≤ slpBits (4*p.length + 3) := by
  simpa only [compileNeg_length] using encodeSLP_length (compileNeg_scoped h ne)

/-- Equality can be decided with two queries on binary words. -/
theorem posOracle_zero_iff {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    evalRat p 0 = 0 ↔
      ¬posOracle (encodeSLP (compile p)) ∧ ¬posOracle (encodeSLP (compileNeg p)) := by
  rw [posOracle_encode, posOracle_encode, zero_iff h ne]

theorem posOracle_compile_power {p : RatProg} (h : Safe p) (ne : p ≠ []) (bs : List Bool) :
    posOracle (encodeSLP (compile (power p bs))) ↔ 0 < evalRat p 0 ^ exponent bs :=
  (posOracle_encode _).trans (compile_power_correct h ne bs)

theorem encodeSLP_compile_power_length {p : RatProg} (h : Safe p) (ne : p ≠ [])
    (bs : List Bool) :
    (encodeSLP (compile (power p bs))).length ≤ slpBits (4*p.length + 8*bs.length + 5) := by
  have hn : power p bs ≠ [] := List.length_pos_iff.mp (by rw [power_length]; omega)
  simpa only [compile_power_length] using
    encodeSLP_length (compile_scoped (power_safe h ne bs) hn)

end Recurrence.Complexity
