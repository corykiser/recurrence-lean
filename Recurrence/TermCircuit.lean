import Recurrence.TermCircuitMatrix
import Recurrence.Literal
import Recurrence.OracleBits
import Recurrence.Machine

/-!
# A single PosSLP query for a binary-indexed recurrence term

The program constructs the companion matrix, takes its power by repeated
squaring with shared registers and computes the first coordinate of its
action on the initial values. The bounds concern the generated circuit and
the bits written to the oracle. They hold for every rational recurrence,
including order zero. Selecting an index and implementing the constructor on
the oracle machine are separate computational tasks.
-/

namespace Recurrence.Complexity.TermCircuit

open Circuits

/-- Shift the window of recurrence terms by one position. -/
def companion (x : Input) : Square x.E.order :=
  Matrix.of fun i j =>
    if h : i.val + 1 < x.E.order then
      if (⟨i.val + 1, h⟩ : Fin x.E.order) = j then 1 else 0
    else x.E.coeffs j

noncomputable def window (x : Input) (n : ℕ) (i : Fin x.E.order) : ℚ := x.seq (n + i.val)

theorem companion_step (x : Input) (n : ℕ) :
    (companion x).mulVec (window x n) = window x (n+1) := by
  funext i
  change (∑ j, companion x i j * x.seq (n + j.val)) = x.seq (n+1+i.val)
  by_cases h : i.val + 1 < x.E.order
  · simp only [companion, Matrix.of_apply, dite_eq_left h, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_ite_eq]
    congr 1
    change n + (i.val + 1) = n + 1 + i.val
    omega
  · simp only [companion, Matrix.of_apply, dite_eq_right h]
    rw [← x.solves n]
    congr 1
    omega

theorem companion_power (x : Input) (n : ℕ) :
    ((companion x) ^ n).mulVec x.init = window x n := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    funext i
    exact (by simpa only [window, Nat.zero_add] using (x.seq_init i).symm)
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, companion_step]

theorem literal_built {p : RatProg} (hp : Safe p) (x : ℚ) {k : ℕ}
    (hk : 2 * Input.ratBits x ≤ k) : Built p (literalRat p x) x k := by
  obtain ⟨s, he, hs⟩ := literalRat_extends p x
  refine ⟨⟨s, he⟩, literalRat_safe hp x, ?_, literalRat_value p x,
    (literalRat_length p x).trans (Nat.add_le_add_left hk _)⟩
  apply List.length_pos_iff.mp
  rw [he, List.length_append]
  omega

def companionEntry (x : Input) (ij : Cell x.E.order) (p : RatProg) : RatProg :=
  if h : ij.1.val + 1 < x.E.order then
    flag (decide ((⟨ij.1.val + 1, h⟩ : Fin x.E.order) = ij.2)) p
  else literalRat p (x.E.coeffs ij.2)

/-- The batch visits the tail first. Reversing columns lets it read the
coefficient row in the order of the original encoding. -/
def companionGrid (d : ℕ) :=
  (List.finRange d).product (List.finRange d).reverse

theorem companionGrid_length (d : ℕ) : (companionGrid d).length = d * d := by
  change (List.finRange d ×ˢ (List.finRange d).reverse).length = d * d
  rw [List.length_product, List.length_reverse, List.length_finRange]

theorem companionGrid_all {d : ℕ} (ij : Cell d) : ij ∈ companionGrid d :=
  List.mem_product.mpr ⟨List.mem_finRange _, List.mem_reverse.mpr (List.mem_finRange _)⟩

def companionBank (x : Input) : MatBank x.E.order :=
  batch [] (companionEntry x) (companionGrid x.E.order)

theorem companion_stored (x : Input) :
    Stored [] (companionBank x) (cells (companion x))
      (x.E.order * x.E.order * (2 * x.encode.length + 1)) := by
  rw [← companionGrid_length]
  refine batch_stored (p := []) trivial ?_ _ companionGrid_all
  intro ij p _ hp
  by_cases h : ij.1.val + 1 < x.E.order
  · let i : Fin x.E.order := ⟨ij.1.val + 1, h⟩
    have hb : Built p (companionEntry x ij p) (cells (companion x) ij) 1 := by
      simpa only [companionEntry, cells, companion, Matrix.of_apply, dite_eq_left h,
        decide_eq_true_eq, i] using flag_built (decide (i = ij.2)) hp
    exact ⟨hb.extendsOld, hb.safe, hb.nonempty, hb.value, hb.length.trans (by omega)⟩
  · simp only [companionEntry, cells, companion, Matrix.of_apply, dite_eq_right h]
    have := max_coeff_bits x ij.2
    exact literal_built hp _ (by omega)

def initBank (x : Input) (p : RatProg) : Bank (Fin x.E.order) :=
  batch p (fun i q => literalRat q (x.init i)) (List.finRange x.E.order).reverse

theorem init_stored (x : Input) {p : RatProg} (hp : Safe p) :
    Stored p (initBank x p) x.init (x.E.order * (2 * x.encode.length)) := by
  have hb := batch_stored (u := x.init) (f := fun i q => literalRat q (x.init i))
    (k := 2 * x.encode.length) hp
    (fun i _ _ h => literal_built h _ (Nat.mul_le_mul_left 2 (max_init_bits x i)))
    (List.finRange x.E.order).reverse (fun i => List.mem_reverse.mpr (List.mem_finRange i))
  rw [List.length_reverse, List.length_finRange] at hb
  exact hb

/-- A polynomial in order, binary recurrence length and index length. -/
def budget (d L b : ℕ) :=
  d * d * (2 * L + 1) + powCost d b + d * (2 * L) + (2 * d + 1)

/-- Compute a chosen coordinate of the advanced recurrence window. -/
def coordinate (x : Input) (i : Fin x.E.order) (bs : List Bool) : RatProg :=
  let a := powBank (companionBank x) bs
  let v := initBank x a.code
  dot v.code (fun j => a.reg (i,j)) v.reg (List.finRange x.E.order)

theorem coordinate_built (x : Input) (i : Fin x.E.order) (bs : List Bool) :
    Built [] (coordinate x i bs) (x.seq (exponent bs + i.val))
      (budget x.E.order x.encode.length bs.length) := by
  have ha := companion_stored x
  have hm := pow_stored (a := companionBank x) (A := companion x)
    ha.safe (fun i j => ha.entries (i, j)) bs
  have hv := init_stored x hm.safe
  let M := (companion x) ^ exponent bs
  have hdot := dot_fin (u := fun j => M i j) (v := x.init)
    (a := fun j => (powBank (companionBank x) bs).reg (i,j)) hv.safe
    (fun j => (hm.entries (i, j)).extend hv.extendsOld) hv.entries
  refine ⟨ha.extendsOld.trans (hm.extendsOld.trans (hv.extendsOld.trans hdot.extendsOld)),
    hdot.safe, hdot.nonempty, ?_, hdot.length.trans ?_⟩
  · exact hdot.value.trans (congrFun (companion_power x (exponent bs)) i)
  · have h₀ := ha.length
    have h₁ := hm.length
    have h₂ := hv.length
    unfold budget
    omega

/-- Program producing the exact n-th term, also when the input order is zero. -/
def term (x : Input) (n : ℕ) : RatProg :=
  if hd : 0 < x.E.order then coordinate x ⟨0, hd⟩ n.bits else [.zero]

theorem term_built (x : Input) (n : ℕ) :
    Built [] (term x n) (x.seq n) (budget x.E.order x.encode.length n.bits.length) := by
  unfold term
  split
  · rename_i hd
    simpa only [exponent_bits, Nat.add_zero] using coordinate_built x ⟨0, hd⟩ n.bits
  · rename_i hd
    have hz : x.E.order = 0 := by omega
    have h := x.solves n
    have : IsEmpty (Fin x.E.order) := ⟨fun i => hd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    rw [Finset.sum_of_isEmpty, hz, Nat.add_zero] at h
    rw [h]
    exact ⟨⟨[.zero], rfl⟩, ⟨trivial, trivial⟩, List.cons_ne_nil _ _, rfl,
      by simp [budget, powCost, hz]⟩

/-- Query for strict negativity of the n-th term. -/
def query (x : Input) (n : ℕ) : Word := encodeSLP (compileNeg (term x n))

theorem query_spec (x : Input) (n : ℕ) : posOracle (query x n) ↔ x.seq n < 0 := by
  have h := term_built x n
  rw [query, posOracle_compileNeg h.safe h.nonempty, h.value]

theorem query_gates (x : Input) (n : ℕ) :
    (compileNeg (term x n)).length ≤ 4 * budget x.E.order x.encode.length n.bits.length + 3 := by
  have h := (term_built x n).length
  rw [List.length_nil, Nat.zero_add] at h
  rw [compileNeg_length]
  omega

theorem query_length (x : Input) (n : ℕ) :
    (query x n).length ≤ slpBits (4 * budget x.E.order x.encode.length n.bits.length + 3) := by
  have h := term_built x n
  exact (encodeSLP_length (compileNeg_scoped h.safe h.nonempty)).trans
    (slpBits_mono (query_gates x n))

/-- The general size bound is linear in the input and index lengths at fixed order. -/
theorem budget_four {d : ℕ} (hd : d ≤ 4) (L b : ℕ) :
    budget d L b ≤ 40*L + 288*b + 41 := by
  have hsq := Nat.mul_le_mul hd hd
  have hmul : mulCost d ≤ 144 := Nat.mul_le_mul hsq (show 2*d+1 ≤ 9 by omega)
  have hpow := Nat.mul_le_mul_left b (Nat.mul_le_mul_left 2 hmul)
  have hbase := Nat.mul_le_mul_right (2*L+1) hsq
  have hinit := Nat.mul_le_mul_right (2*L) hd
  unfold budget powCost
  omega

theorem query_gates_four (x : Input) (hd : x.E.order ≤ 4) (n : ℕ) :
    (compileNeg (term x n)).length ≤ 160*x.encode.length + 1152*n.bits.length + 167 := by
  have h := budget_four hd x.encode.length n.bits.length
  exact (query_gates x n).trans (by omega)

theorem query_length_four (x : Input) (hd : x.E.order ≤ 4) (n : ℕ) :
    (query x n).length ≤ slpBits (160*x.encode.length + 1152*n.bits.length + 167) := by
  have h := term_built x n
  exact (encodeSLP_length (compileNeg_scoped h.safe h.nonempty)).trans
    (slpBits_mono (query_gates_four x hd n))

end Recurrence.Complexity.TermCircuit
