import Recurrence.ParserHorizon

/-!
# A restoring wrapper for tests of integer pairs

The front end has already checked the syntax of the prefixed word.
The wrapper keeps a reversed copy of that word at the bottom of the
query stack. At each field it moves the numerator through the work
stack onto the query stack. The denominator is now exposed on input.
A successful pair test consumes just these two natural-number codes.
-/
namespace Recurrence.Complexity.ParserMachine

/-- A local test must preserve both tails. The denominator is on input
and the numerator is on the query stack. -/
def ChecksPair {Q : Type} (O : Word → Prop) (A : Machine Q) (k : ℕ) : Prop :=
  ∀ (x y : ℕ) (t u : Word), ∃ n b,
    Runs O A A.start ⟨Input.natCode x ++ t, [], Input.natCode y ++ u⟩ n b ⟨t, [], u⟩ ∧
      n ≤ 2^k*(x.bits.length+y.bits.length+1)^2 ∧ (b = true ↔ Nat.Coprime x y)

namespace ReducedWrapper

inductive Phase where
  | save
  | rewind
  | header (second : Bool)
  | digit (second : Bool)
  | fields
  | copy
  | copyDigit
  | transfer
  | restore
  deriving Fintype

variable {Q : Type}

private def afterHeader (second : Bool) : Phase :=
  if second then .fields else .header true

/-- The wrapper does not consult the oracle outside a pair test. -/
def machine (A : Machine Q) : Machine (Phase ⊕ Q) where
  start := .inl .save
  code
  | .inl .save, some b, _, _, _ => .move (.inl .save) .pop (.push b) (.push b)
  | .inl .save, none, _, _, _ => .move (.inl .rewind) .keep .keep .keep
  | .inl .rewind, _, some b, _, _ => .move (.inl .rewind) (.push b) .pop .keep
  | .inl .rewind, _, none, _, _ => .move (.inl (.header false)) .keep .keep .keep
  | .inl (.header s), some true, _, _, _ => .move (.inl (.digit s)) .pop .keep .keep
  | .inl (.header s), some false, _, _, _ => .move (.inl (afterHeader s)) .pop .keep .keep
  | .inl (.digit s), _, _, _, _ => .move (.inl (.header s)) .pop .keep .keep
  | .inl .fields, none, _, _, _ => .move (.inl .restore) .keep .keep .keep
  | .inl .fields, some _, _, _, _ => .move (.inl .copy) .pop .keep .keep
  | .inl .copy, some true, _, _, _ => .move (.inl .copyDigit) .pop (.push true) .keep
  | .inl .copy, some false, _, _, _ => .move (.inl .transfer) .pop (.push false) .keep
  | .inl .copyDigit, some b, _, _, _ => .move (.inl .copy) .pop (.push b) .keep
  | .inl .transfer, _, some b, _, _ => .move (.inl .transfer) .keep .pop (.push b)
  | .inl .transfer, _, none, _, _ => .move (.inr A.start) .keep .keep .keep
  | .inl .restore, _, _, some b, _ => .move (.inl .restore) (.push b) .keep .pop
  | .inl .restore, _, _, none, _ => .halt true
  | .inl _, _, _, _, _ => .halt false
  | .inr q, x, y, z, o =>
    match A.code q x y z o with
    | .move r a b c => .move (.inr r) a b c
    | .halt false => .halt false
    | .halt true => .move (.inl .fields) .keep .keep .keep

variable {A : Machine Q} {O : Word → Prop} {q : Q} {t mid out : Tapes}
  {n m : ℕ} {v : Bool}

private theorem pairNo (h : Runs O A q t n false out) :
    Runs O (machine A) (.inr q) t n false out := by
  generalize hv : false = b at h
  induction h with
  | done h =>
    cases hv
    exact .done (by unfold Machine.read at *; simp only [machine, h])
  | more h _ ih =>
    exact .more (by unfold Machine.read at *; simp only [machine, h]) (ih hv)

private theorem pairYes (h : Runs O A q t n true mid)
    (g : Runs O (machine A) (.inl .fields) mid m v out) :
    Runs O (machine A) (.inr q) t (n + m) v out := by
  generalize hv : true = b at h
  induction h with
  | done h =>
    cases hv
    rw [Nat.one_add]
    exact .more (r := .inl .fields) (a := .keep) (b := .keep) (c := .keep)
      (by unfold Machine.read at *; simp only [machine, h]) g
  | more h _ ih =>
    rw [Nat.succ_add]
    exact .more (by unfold Machine.read at *; simp only [machine, h]) (ih g hv)

private theorem save (w s : Word)
    (h : Runs O (machine A) (.inl .rewind)
      ⟨[],w.reverse ++ s,w.reverse ++ s⟩ n v out) :
    Runs O (machine A) (.inl .save) ⟨w,s,s⟩ (n+1+w.length) v out := by
  induction w generalizing s with
  | nil =>
    exact .more (r := .inl .rewind) (a := .keep) (b := .keep) (c := .keep) rfl h
  | cons c w ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    exact .more (r := .inl .save) (a := .pop) (b := .push c) (c := .push c)
      rfl (ih (c :: s) h)

private theorem rewind (w s u : Word)
    (h : Runs O (machine A) (.inl (.header false)) ⟨s.reverse ++ w,[],u⟩ n v out) :
    Runs O (machine A) (.inl .rewind) ⟨w,s,u⟩ (n+1+s.length) v out := by
  induction s generalizing w with
  | nil =>
    exact .more (r := .inl (.header false)) (a := .keep) (b := .keep) (c := .keep) rfl h
  | cons c s ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    exact .more (r := .inl .rewind) (a := .push c) (b := .pop) (c := .keep)
      rfl (ih (c :: w) h)

private theorem code_zero : Input.natCode 0 = [false] := by
  unfold Input.natCode
  rw [show (0 : ℕ).bits = [] by simp]
  rfl

private theorem code_bit (b : Bool) (x : ℕ) (hx : x = 0 → b = true) :
    Input.natCode (Nat.bit b x) = true :: b :: Input.natCode x := by
  unfold Input.natCode
  rw [Nat.bits_append_bit x b hx]
  rfl

private theorem skipHeader (s : Bool) (x : ℕ) (w u : Word)
    (h : Runs O (machine A) (.inl (afterHeader s)) ⟨w,[],u⟩ n v out) :
    Runs O (machine A) (.inl (.header s)) ⟨Input.natCode x ++ w,[],u⟩
      (n + (Input.natCode x).length) v out := by
  induction x using Nat.binaryRec' with
  | zero =>
    rw [code_zero]
    exact .more (r := .inl (afterHeader s)) (a := .pop) (b := .keep) (c := .keep) rfl h
  | bit b x hx ih =>
    rw [code_bit b x hx]
    exact .more (r := .inl (.digit s)) (a := .pop) (b := .keep) (c := .keep) rfl
      (.more (r := .inl (.header s)) (a := .pop) (b := .keep) (c := .keep) rfl ih)

private theorem copy (x : ℕ) (w s u : Word)
    (h : Runs O (machine A) (.inl .transfer)
      ⟨w,(Input.natCode x).reverse ++ s,u⟩ n v out) :
    Runs O (machine A) (.inl .copy) ⟨Input.natCode x ++ w,s,u⟩
      (n + (Input.natCode x).length) v out := by
  induction x using Nat.binaryRec' generalizing s with
  | zero =>
    rw [code_zero] at *
    exact .more (r := .inl .transfer) (a := .pop) (b := .push false) (c := .keep) rfl h
  | bit b x hx ih =>
    rw [code_bit b x hx] at h ⊢
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    exact .more (r := .inl .copyDigit) (a := .pop) (b := .push true) (c := .keep) rfl
      (.more (r := .inl .copy) (a := .pop) (b := .push b) (c := .keep) rfl
        (ih (b :: true :: s) h))

private theorem transfer (w s u : Word)
    (h : Runs O (machine A) (.inr A.start) ⟨w,[],s.reverse ++ u⟩ n v out) :
    Runs O (machine A) (.inl .transfer) ⟨w,s,u⟩ (n+1+s.length) v out := by
  induction s generalizing u with
  | nil =>
    exact .more (r := .inr A.start) (a := .keep) (b := .keep) (c := .keep) rfl h
  | cons c s ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    exact .more (r := .inl .transfer) (a := .keep) (b := .pop) (c := .push c)
      rfl (ih (c :: u) h)

private theorem restore (w s : Word) :
    Runs O (machine A) (.inl .restore) ⟨w,[],s⟩ (s.length+1) true
      (Tapes.start (s.reverse ++ w)) := by
  induction s generalizing w with
  | nil => exact .done rfl
  | cons c s ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .more (r := .inl .restore) (a := .push c) (b := .keep) (c := .pop)
      rfl (ih (c :: w))

private theorem startField (f : Field) (w u : Word)
    (h : Runs O (machine A) (.inr A.start)
      ⟨Input.natCode f.den ++ w,[],Input.natCode f.num ++ u⟩ n v out) :
    Runs O (machine A) (.inl .fields) ⟨f.code ++ w,[],u⟩
      (n + 2 * (Input.natCode f.num).length + 2) v out := by
  have h₁ := transfer (Input.natCode f.den ++ w) (Input.natCode f.num).reverse u
    (A := A) (O := O) (n := n) (v := v) (out := out) (by rwa [List.reverse_reverse])
  rw [List.length_reverse] at h₁
  have h₂ := copy f.num (Input.natCode f.den ++ w) [] u
    (A := A) (O := O) (n := n+1+(Input.natCode f.num).length) (v := v) (out := out)
    (by rwa [List.append_nil])
  rw [Field.code, List.cons_append, List.append_assoc]
  rw [show n + 2 * (Input.natCode f.num).length + 2 =
    n+1+(Input.natCode f.num).length+(Input.natCode f.num).length+1 by omega]
  exact .more (r := .inl .copy) (a := .pop) (b := .keep) (c := .keep) rfl h₂

private def allowance (k L : ℕ) := 2*L+2+2^k*(L+1)^2

private theorem fields {k : ℕ} (h : ChecksPair O A k) (w : Word) (fs : List Field)
    (hl : (fs.flatMap Field.code).length ≤ w.length) :
    ∃ n b out, Runs O (machine A) (.inl .fields)
      ⟨fs.flatMap Field.code,[],w.reverse⟩ n b out ∧
      n ≤ w.length + 2 + fs.length * allowance k w.length ∧
      (b = true ↔ ∀ f ∈ fs, f.reduced) ∧ (b = true → out = Tapes.start w) := by
  induction fs with
  | nil =>
    have h₁ := restore (A := A) (O := O) [] w.reverse
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₁
    refine ⟨w.length+2,true,Tapes.start w,?_,by simp,by simp,fun _ => rfl⟩
    exact .more (r := .inl .restore) (a := .keep) (b := .keep) (c := .keep) rfl h₁
  | cons f fs ih =>
    rw [List.flatMap_cons, List.length_append, Field.code, List.length_cons,
      List.length_append] at hl
    obtain ⟨m,c,u,hr,hm,hc,hu⟩ := ih (by omega)
    obtain ⟨n,b,hp,hn,hb⟩ := h f.den f.num (fs.flatMap Field.code) w.reverse
    rw [Nat.coprime_comm] at hb
    change b = true ↔ f.reduced at hb
    have htime : n + 2 * (Input.natCode f.num).length + 2 ≤ allowance k w.length := by
      have h₁ : f.den.bits.length + f.num.bits.length + 1 ≤ w.length + 1 := by
        rw [Input.natCode_length,Input.natCode_length] at hl
        omega
      have h₂ := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
      unfold allowance
      omega
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,List.forall_mem_cons]
    cases b with
    | false =>
      have hf : ¬f.reduced := fun e => Bool.false_ne_true (hb.mpr e)
      exact ⟨_,_,_,startField f _ _ (pairNo hp),by omega,by simp [hf],by simp⟩
    | true =>
      have hf := hb.mp rfl
      exact ⟨_,_,_,startField f _ _ (pairYes hp hr),by omega,by simp only [hf,true_and,hc],hu⟩

private theorem time (k L : ℕ) :
    L + 2 + 8 * allowance k L + 3*L + 2 ≤ 2^(k+4)*(L+2)^2 := by
  have h₁ : 4*(L+1) ≤ 2^k*(L+2)^2 := by
    refine le_trans (b := (L+2)^2) ?_
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^k))
    nlinarith
  have h₂ := Nat.mul_le_mul_left (2^k)
    (Nat.pow_le_pow_left (by omega : L+1 ≤ L+2) 2)
  calc
    _ ≤ 16*(2^k*(L+2)^2) := by unfold allowance; omega
    _ = 2^(k+4)*(L+2)^2 := by rw [pow_add]; ring


private theorem enter (w : Word)
    (h : Runs O (machine A) (.inl (.header false)) ⟨w,[],w.reverse⟩ n v out) :
    Runs O (machine A) (machine A).start (Tapes.start w)
      (n+1+w.length+1+w.length) v out := by
  have h₁ := rewind [] w.reverse w.reverse (A := A) (O := O) (n := n) (v := v)
    (out := out) (by rwa [List.reverse_reverse,List.append_nil])
  rw [List.length_reverse] at h₁
  apply save w []
  rwa [List.append_nil]

theorem check_cost {k : ℕ} (h : ChecksPair O A k) (H d : ℕ) (fs : List Field)
    (hd : d ≤ 4) (hl : fs.length = 2*d) :
    let w := Input.natCode H ++ (Input.natCode d ++ fs.flatMap Field.code)
    ∃ n b u, Runs O (machine A) (machine A).start (Tapes.start w) n b u ∧
      n ≤ 2^(k+4)*(w.length+2)^2 ∧ (b = true ↔ ∀ f ∈ fs, f.reduced) ∧
      (b = true → u = Tapes.start w) := by
  let w := Input.natCode H ++ (Input.natCode d ++ fs.flatMap Field.code)
  have hw : w.length = (Input.natCode H).length + ((Input.natCode d).length +
      (fs.flatMap Field.code).length) := by simp only [w,List.length_append]
  obtain ⟨n,b,u,hr,hn,hb,hu⟩ := fields h w fs (by omega)
  have h₁ := skipHeader true d (fs.flatMap Field.code) w.reverse hr
  have h₂ := skipHeader false H (Input.natCode d ++ fs.flatMap Field.code) w.reverse h₁
  refine ⟨_,_,_,enter w h₂,?_,hb,hu⟩
  change _ ≤ 2^(k+4)*(w.length+2)^2
  have h₃ := Nat.mul_le_mul_right (allowance k w.length) (show fs.length ≤ 8 by omega)
  exact le_trans (by omega) (time k w.length)

theorem check {k : ℕ} (h : ChecksPair O A k) : ChecksReduced O (machine A) (k+6) := by
  intro H d fs hd hl
  let w := Input.natCode H ++ (Input.natCode d ++ fs.flatMap Field.code)
  obtain ⟨n,b,u,hr,hn,hb,hu⟩ := check_cost h H d fs hd hl
  refine ⟨_,_,_,hr,hn.trans ?_,hb,fun _ => hu⟩
  change 2^(k+4)*(w.length+2)^2 ≤ (w.length+2)^(k+6)
  rw [show k+6 = k+4+2 by omega,pow_add (w.length+2)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end ReducedWrapper

theorem ChecksPair.reduced {Q : Type} {O : Word → Prop} {A : Machine Q} {k : ℕ}
    (h : ChecksPair O A k) : ChecksReduced O (ReducedWrapper.machine A) (k+6) :=
  ReducedWrapper.check h

theorem ChecksPair.valid_filter {Q : Type} [Fintype Q] {O : Word → Prop}
    {A : Machine Q} {k : ℕ} (h : ChecksPair O A k) : FiltersInOracleP O Valid :=
  h.reduced.valid_filter

end Recurrence.Complexity.ParserMachine
