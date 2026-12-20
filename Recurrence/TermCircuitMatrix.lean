import Recurrence.TermCircuitBase

/-!
# Binary matrix powers with shared gates

A matrix is represented by a table of references to the same rational program.
Each product appends one dot product per entry. Squaring reads the same table
twice. Its input circuit appears only once in the resulting program.
-/

namespace Recurrence.Complexity.TermCircuit
open Circuits

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℚ
abbrev Cell (d : ℕ) := Fin d × Fin d
abbrev MatBank (d : ℕ) := Bank (Cell d)

def grid (d : ℕ) := (List.finRange d).product (List.finRange d)

theorem grid_length (d : ℕ) : (grid d).length = d * d := by
  change (List.finRange d ×ˢ List.finRange d).length = d * d
  rw [List.length_product, List.length_finRange]

variable {d : ℕ}

theorem grid_all (c : Cell d) : c ∈ grid d :=
  List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

def cells (A : Square d) (c : Cell d) := A c.1 c.2

/-- Constant zero and one each need only one gate. -/
def flag (b : Bool) (p : RatProg) : RatProg := (if b then .one else .zero) :: p

theorem flag_built (b : Bool) {p : RatProg} (hp : Safe p) :
    Built p (flag b p) (if b then 1 else 0) 1 := by
  cases b
  · exact ⟨⟨[.zero], rfl⟩, ⟨hp, trivial⟩, List.cons_ne_nil _ _, rfl, le_rfl⟩
  · exact ⟨⟨[.one], rfl⟩, ⟨hp, trivial⟩, List.cons_ne_nil _ _, rfl, le_rfl⟩

def identityBank (d : ℕ) (p : RatProg) : MatBank d :=
  batch p (fun ij => flag (decide (ij.1 = ij.2))) (grid d)

theorem identity_stored (d : ℕ) {p : RatProg} (hp : Safe p) :
    Stored p (identityBank d p) (cells (1 : Square d)) (d * d) := by
  have h := batch_stored (f := fun ij : Cell d => flag (decide (ij.1 = ij.2)))
    (u := cells (1 : Square d)) (k := 1) hp
    (fun ij _ _ hq => by
      simpa only [cells, Matrix.one_apply, decide_eq_true_eq]
        using flag_built (decide (ij.1 = ij.2)) hq) (grid d) grid_all
  rw [grid_length, Nat.mul_one] at h
  exact h

def mulBank (a b : MatBank d) : MatBank d :=
  batch a.code (fun ij p => dot p (fun k => a.reg (ij.1, k))
    (fun k => b.reg (k, ij.2)) (List.finRange d)) (grid d)

def mulCost (d : ℕ) := d * d * (2 * d + 1)

theorem mul_stored {p : RatProg} {a b : MatBank d} {A B : Square d} {k : ℕ}
    (ha : Stored p a (cells A) k)
    (hb : ∀ i j, Holds a.code (b.reg (i,j)) (B i j)) :
    Stored p (mulBank a b) (cells (A * B)) (k + mulCost d) := by
  have hx : Stored a.code (mulBank a b) (cells (A * B)) ((grid d).length * (2*d+1)) := by
    refine batch_stored ha.safe ?_ (grid d) grid_all
    intro ij q he hq
    unfold cells
    rw [Matrix.mul_apply]
    exact dot_fin (u := fun i => A ij.1 i) (v := fun i => B i ij.2) hq
      (fun i => (ha.entries (ij.1, i)).extend he)
      (fun i => (hb i ij.2).extend he)
  rw [grid_length] at hx
  refine ⟨ha.extendsOld.trans hx.extendsOld, hx.safe, hx.length.trans ?_, hx.entries⟩
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right ha.length _

/-- The exponent is read least significant bit first. -/
def powBank (a : MatBank d) : List Bool → MatBank d
  | [] => identityBank d a.code
  | bit :: bs =>
    let m := powBank a bs
    let sq := mulBank m m
    if bit then mulBank sq a else sq

def powCost (d bits : ℕ) := d * d + bits * (2 * mulCost d)

theorem pow_stored {a : MatBank d} {A : Square d} (hs : Safe a.code)
    (hv : ∀ i j, Holds a.code (a.reg (i,j)) (A i j)) (bs : List Bool) :
    Stored a.code (powBank a bs) (cells (A ^ exponent bs)) (powCost d bs.length) := by
  induction bs with
  | nil =>
    simpa only [powBank, exponent, pow_zero, List.length_nil, powCost, Nat.zero_mul,
      Nat.add_zero] using identity_stored d hs
  | cons bit bs ih =>
    have sq := mul_stored (B := A ^ exponent bs) (b := powBank a bs)
      ih (fun i j => ih.entries (i,j))
    have hcost : powCost d (bit :: bs).length =
        powCost d bs.length + mulCost d + mulCost d := by
      rw [List.length_cons, powCost, powCost, Nat.succ_mul]
      omega
    rw [hcost]
    cases bit
    · simp only [powBank, Bool.false_eq_true, ite_false, exponent, Nat.add_zero, two_mul, pow_add]
      exact ⟨sq.extendsOld, sq.safe, sq.length.trans (by omega), sq.entries⟩
    · have tri := mul_stored (B := A) (b := a) sq
        (fun i j => (hv i j).extend sq.extendsOld)
      simpa only [powBank, ite_true, exponent, two_mul, pow_add, pow_one] using tri

end Recurrence.Complexity.TermCircuit
