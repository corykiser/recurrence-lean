import Recurrence.ParserBridge
import Recurrence.Corollary
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.DeriveFintype

/-!
# A finite-state filter on the original machine

This machine checks the order, exact number of rational fields, canonical
binary digits, signs and nonzero denominators. The filter leaves the original
word untouched and the scratch stacks empty. Coprimality is a separate
arithmetic check in the full decoder.
-/

namespace Recurrence.Complexity.ParserMachine

open Recurrence.Complexity.Parser

/-- A recognizer whose finite state witness is needed only in a proof. -/
structure Reader where
  State : Type
  finite : Nonempty (Fintype State)
  start : State
  step : State → Bool → State
  done : State → Bool

namespace Reader

def run (p : Reader) (q : p.State) : Word → Bool
  | [] => p.done q
  | b :: w => p.run (p.step q b) w

def accepts (p : Reader) (w : Word) := p.run p.start w = true

/-- Store the input on the work stack while scanning, then restore it. -/
def machine (p : Reader) : Machine (p.State ⊕ Bool) where
  start := .inl p.start
  code
  | .inl q, some b, _, _, _ => .move (.inl (p.step q b)) .pop (.push b) .keep
  | .inl q, none, _, _, _ => .move (.inr (p.done q)) .keep .keep .keep
  | .inr v, _, some b, _, _ => .move (.inr v) (.push b) .pop .keep
  | .inr v, _, none, _, _ => .halt v

private theorem restore (p : Reader) (O : Word → Prop) (b : Bool) (w t : Word) :
    Runs O p.machine (.inr b) ⟨w,t,[]⟩ (t.length+1) b (Tapes.start (t.reverse ++ w)) := by
  induction t generalizing w with
  | nil => exact .done rfl
  | cons c t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact .more (r := .inr b) (a := .push c) (b := .pop) (c := .keep)
      rfl (ih (c :: w))

private theorem scan (p : Reader) (O : Word → Prop) (q : p.State) (w t : Word) :
    Runs O p.machine (.inl q) ⟨w,t,[]⟩ (2*w.length+t.length+2)
      (p.run q w) (Tapes.start (t.reverse ++ w)) := by
  induction w generalizing q t with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, run]
    exact .more (r := .inr (p.done q)) (a := .keep) (b := .keep) (c := .keep)
      rfl (restore p O _ [] t)
  | cons c w ih =>
    have h := ih (p.step q c) (c :: t)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    rw [show 2*(c :: w).length + t.length + 2 =
      (2*w.length+(c :: t).length+2)+1 by simp only [List.length_cons]; omega]
    exact .more (r := .inl (p.step q c)) (a := .pop) (b := .push c) (c := .keep) rfl h

theorem machine_runs (p : Reader) (O : Word → Prop) (w : Word) :
    Runs O p.machine p.machine.start (Tapes.start w) (2*w.length+2) (p.run p.start w)
      (Tapes.start w) := by
  simpa only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append] using!
    scan p O p.start w []

theorem filters (p : Reader) (O : Word → Prop) : FiltersInOracleP O p.accepts := by
  obtain ⟨h⟩ := p.finite
  refine ⟨p.State ⊕ Bool, inferInstance, p.machine, 2, fun w =>
    ⟨_,_,_,machine_runs p O w, ?_, Iff.rfl, fun _ => rfl⟩⟩
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add]
  omega

def reject : Reader where
  State := Unit
  finite := ⟨inferInstance⟩
  start := ()
  step _ _ := ()
  done _ := false

def finish : Reader where
  State := Bool
  finite := ⟨inferInstance⟩
  start := true
  step _ _ := false
  done q := q

theorem reject_spec (w : Word) : ¬reject.accepts w := by
  induction w with
  | nil => exact Bool.false_ne_true
  | cons b w ih => exact ih

theorem finish_spec (w : Word) : finish.accepts w ↔ w = [] := by
  have hn (v : Word) : finish.run false v = false := by
    induction v with
    | nil => rfl
    | cons b v ih => exact ih
  cases w with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons b v =>
    change finish.run false v = true ↔ _
    simp [hn]

def branch (p q : Reader) : Reader where
  State := Option (p.State ⊕ q.State)
  finite := by
    obtain ⟨_⟩ := p.finite
    obtain ⟨_⟩ := q.finite
    exact ⟨inferInstance⟩
  start := none
  step
    | none, false => some (.inl p.start)
    | none, true => some (.inr q.start)
    | some (.inl i), b => some (.inl (p.step i b))
    | some (.inr i), b => some (.inr (q.step i b))
  done
    | none => false
    | some (.inl i) => p.done i
    | some (.inr i) => q.done i

theorem branch_left (p q : Reader) (w : Word) :
    (branch p q).accepts (false :: w) ↔ p.accepts w := by
  have h (i : p.State) :
      (branch p q).run (some (.inl i)) w = p.run i w := by
    induction w generalizing i with
    | nil => rfl
    | cons b w ih => exact ih (p.step i b)
  exact iff_of_eq (congrArg (fun r => r = true) (h p.start))

theorem branch_right (p q : Reader) (w : Word) :
    (branch p q).accepts (true :: w) ↔ q.accepts w := by
  have h (i : q.State) :
      (branch p q).run (some (.inr i)) w = q.run i w := by
    induction w generalizing i with
    | nil => rfl
    | cons b w ih => exact ih (q.step i b)
  exact iff_of_eq (congrArg (fun r => r = true) (h q.start))

def either (p q : Reader) : Reader where
  State := p.State × q.State
  finite := by
    obtain ⟨_⟩ := p.finite
    obtain ⟨_⟩ := q.finite
    exact ⟨inferInstance⟩
  start := (p.start,q.start)
  step x b := (p.step x.1 b, q.step x.2 b)
  done x := p.done x.1 || q.done x.2

theorem either_spec (p q : Reader) (w : Word) :
    (either p q).accepts w ↔ p.accepts w ∨ q.accepts w := by
  have h (i : p.State) (j : q.State) :
      (either p q).run (i,j) w = (p.run i w || q.run j w) := by
    induction w generalizing i j with
    | nil => rfl
    | cons b w ih => exact ih (p.step i b) (q.step j b)
  exact (iff_of_eq (congrArg (fun r => r = true) (h p.start q.start))).trans (iff_of_eq (Bool.or_eq_true _ _))

def literal : Word → Reader → Reader
  | [], p => p
  | false :: w, p => branch (literal w p) reject
  | true :: w, p => branch reject (literal w p)

theorem literal_spec (u : Word) (p : Reader) (w : Word) :
    (literal u p).accepts w ↔ ∃ r, w = u ++ r ∧ p.accepts r := by
  induction u generalizing w with
  | nil => simp [literal]
  | cons b u ih =>
    cases w with
    | nil =>
      cases b <;> exact ⟨fun h => (Bool.false_ne_true h).elim, by simp⟩
    | cons c w =>
      cases b <;> cases c <;>
        simp [literal, branch_left, branch_right, reject_spec, ih]

inductive Phase where
  | marker (mayStop : Bool)
  | digit
  | failed
  deriving Fintype

/-- A zero marker ends a natural only after a high one, except when
an empty field is permitted and no digit has yet been read. -/
def number (mayZero : Bool) (p : Reader) : Reader where
  State := Phase ⊕ p.State
  finite := by
    obtain ⟨_⟩ := p.finite
    exact ⟨inferInstance⟩
  start := .inl (.marker mayZero)
  step
    | .inl (.marker true), false => .inr p.start
    | .inl (.marker false), false => .inl .failed
    | .inl (.marker _), true => .inl .digit
    | .inl .digit, b => .inl (.marker b)
    | .inl .failed, _ => .inl .failed
    | .inr q, b => .inr (p.step q b)
  done
    | .inl _ => false
    | .inr q => p.done q

private theorem number_pass (m : Bool) (p : Reader) (q : p.State) (w : Word) :
    (number m p).run (.inr q) w = p.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact ih (p.step q b)

private theorem number_fail (m : Bool) (p : Reader) (w : Word) :
    (number m p).run (.inl .failed) w = false := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem number_marker (m z : Bool) (p : Reader) (w : Word) :
    (number m p).run (.inl (.marker z)) w = true ↔
      ∃ a r, (natural w).answer = some (a,r) ∧ (a = 0 → z = true) ∧ p.accepts r := by
  induction w using natural.induct generalizing z with
  | case1 =>
    exact ⟨fun h => (Bool.false_ne_true h).elim, by simp [natural, bad]⟩
  | case2 w =>
    cases z with
    | false =>
      change (number m p).run (.inl .failed) w = true ↔ _
      simp [number_fail, natural, ok]
    | true =>
      change (number m p).run (.inr p.start) w = true ↔ _
      simp [number_pass, natural, ok, accepts]
  | case3 =>
    cases z <;> exact ⟨fun h => (Bool.false_ne_true h).elim, by simp [natural, bad]⟩
  | case4 b w ih =>
    have eq : (number m p).run (.inl (.marker z)) (true :: b :: w) =
        (number m p).run (.inl (.marker b)) w := by cases z <;> rfl
    rw [eq, ih, natural, answer_charge]
    constructor
    · rintro ⟨a,r,ha,hb,hp⟩
      refine ⟨Nat.bit b a,r,?_,?_,hp⟩
      · rw [answer_next, ha]
        change (digit b a r).answer = _
        rw [digit, ite_eq_left hb]
        rfl
      · intro h
        rw [Nat.bit_val] at h
        cases b <;> simp at h hb
        exact (hb h).elim
    · rintro ⟨a,r,ha,_,hp⟩
      obtain ⟨n,s,hn,hs⟩ := next_some ha
      unfold digit at hs
      split at hs
      · rename_i hb
        change some (Nat.bit b n,s) = some (a,r) at hs
        cases hs
        exact ⟨n,_,hn,hb,hp⟩
      · cases hs

theorem number_spec (m : Bool) (p : Reader) (w : Word) :
    (number m p).accepts w ↔
      ∃ a r, w = Input.natCode a ++ r ∧ (a = 0 → m = true) ∧ p.accepts r := by
  refine (number_marker m m p w).trans ?_
  constructor
  · rintro ⟨a,r,h,g,k⟩
    exact ⟨a,r,(natural_sound h).symm,g,k⟩
  · rintro ⟨a,r,rfl,g,k⟩
    exact ⟨a,r,natural_complete _ _,g,k⟩

end Reader

/-- Canonical components except for the arithmetic coprimality condition. -/
structure Field where
  neg : Bool
  num : ℕ
  den : ℕ
  sign : num = 0 → neg = false
  nonzero : den ≠ 0

def Field.code (f : Field) : Word :=
  f.neg :: (Input.natCode f.num ++ Input.natCode f.den)

def Field.reduced (f : Field) : Prop := f.num.Coprime f.den

namespace Reader

def ratio (p : Reader) : Reader :=
  branch (number true (number false p)) (number false (number false p))

theorem ratio_spec (p : Reader) (w : Word) :
    (ratio p).accepts w ↔ ∃ (f : Field) (r : Word), w = f.code ++ r ∧ p.accepts r := by
  constructor
  · intro h
    cases w with
    | nil => exact (Bool.false_ne_true h).elim
    | cons b w =>
      cases b with
      | false =>
        rw [ratio, branch_left, number_spec] at h
        obtain ⟨a,r,rfl,_,hs⟩ := h
        obtain ⟨d,s,rfl,hd,hp⟩ := (number_spec _ _ _).mp hs
        exact ⟨⟨false,a,d,fun _ => rfl,fun e => Bool.false_ne_true (hd e)⟩,
          s, by simp [Field.code],hp⟩
      | true =>
        rw [ratio, branch_right, number_spec] at h
        obtain ⟨a,r,rfl,ha,hs⟩ := h
        obtain ⟨d,s,rfl,hd,hp⟩ := (number_spec _ _ _).mp hs
        exact ⟨⟨true,a,d,fun e => (Bool.false_ne_true (ha e)).elim,
          fun e => Bool.false_ne_true (hd e)⟩,s,by simp [Field.code],hp⟩
  · rintro ⟨⟨neg,a,d,hs,hd⟩,r,rfl,hp⟩
    have h : (number false p).accepts (Input.natCode d ++ r) :=
      (number_spec _ _ _).mpr ⟨d,r,rfl,fun e => (hd e).elim,hp⟩
    cases neg with
    | false =>
      simp only [ratio, Field.code, List.cons_append, List.append_assoc, branch_left]
      exact (number_spec _ _ _).mpr ⟨a,_,rfl,fun _ => rfl,h⟩
    | true =>
      simp only [ratio, Field.code, List.cons_append, List.append_assoc, branch_right]
      exact (number_spec _ _ _).mpr ⟨a,_,rfl,fun e => (Bool.false_ne_true (hs e).symm).elim,h⟩

def block : ℕ → Reader
  | 0 => finish
  | n+1 => ratio (block n)

theorem block_spec (n : ℕ) (w : Word) :
    (block n).accepts w ↔ ∃ fs : List Field, fs.length = n ∧ w = fs.flatMap Field.code := by
  induction n generalizing w with
  | zero =>
    rw [block, finish_spec]
    simp
  | succ n ih =>
    rw [block, ratio_spec]
    constructor
    · rintro ⟨f,r,rfl,h⟩
      obtain ⟨fs,hl,rfl⟩ := (ih r).mp h
      exact ⟨f :: fs,congrArg Nat.succ hl,rfl⟩
    · rintro ⟨_ | ⟨f,fs⟩,hl,rfl⟩
      · cases hl
      exact ⟨f,fs.flatMap Field.code,rfl,(ih _).mpr ⟨fs,Nat.succ.inj hl,rfl⟩⟩

def order (n : ℕ) := literal (Input.natCode n) (block (2*n))

theorem order_spec (n : ℕ) (w : Word) :
    (order n).accepts w ↔ ∃ fs : List Field, fs.length = 2*n ∧
      w = Input.natCode n ++ fs.flatMap Field.code := by
  rw [order, literal_spec]
  constructor
  · rintro ⟨r,rfl,h⟩
    obtain ⟨fs,hl,rfl⟩ := (block_spec _ _).mp h
    exact ⟨fs,hl,rfl⟩
  · rintro ⟨fs,hl,rfl⟩
    exact ⟨_,rfl,(block_spec _ _).mpr ⟨fs,hl,rfl⟩⟩

def orders : ℕ → Reader
  | 0 => order 0
  | n+1 => either (order (n+1)) (orders n)

theorem orders_spec (n : ℕ) (w : Word) :
    (orders n).accepts w ↔ ∃ d ≤ n, (order d).accepts w := by
  induction n with
  | zero => simp [orders]
  | succ n ih =>
    rw [orders, either_spec, ih]
    constructor
    · rintro (h|⟨d,hd,h⟩)
      · exact ⟨n+1,le_rfl,h⟩
      · exact ⟨d,by omega,h⟩
    · rintro ⟨d,hd,h⟩
      by_cases he : d = n+1
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨d,by omega,h⟩

end Reader

/-- Header and field-level syntax. Only coprimality is omitted. -/
def Layout (w : Word) : Prop :=
  ∃ d ≤ 4, ∃ fs : List Field, fs.length = 2*d ∧ w = Input.natCode d ++ fs.flatMap Field.code

def reader := Reader.orders 4

theorem reader_spec (w : Word) : reader.accepts w ↔ Layout w := by
  simp only [reader, Reader.orders_spec, Reader.order_spec, Layout]

/-- Exact time, including the restoration of the input even on rejection. -/
theorem machine_runs (O : Word → Prop) (w : Word) :
    ∃ b, Runs O reader.machine reader.machine.start (Tapes.start w) (2*w.length+2)
      b (Tapes.start w) ∧ (b = true ↔ Layout w) :=
  ⟨_, reader.machine_runs O w, reader_spec w⟩

theorem layout_filter (O : Word → Prop) : FiltersInOracleP O Layout := by
  have h : Layout = reader.accepts := funext fun w => propext (reader_spec w).symm
  rw [h]
  exact reader.filters O

def Field.ofRat (q : ℚ) : Field :=
  ⟨decide (q.num < 0),q.num.natAbs,q.den,by
    intro ha
    have hz : q.num = 0 := by omega
    simp [hz], q.den_nz⟩

theorem Field.rational (f : Field) (h : f.reduced) : ∃ q : ℚ, f.code = Input.ratCode q := by
  rcases f with ⟨neg,a,d,hs,hd⟩
  let z := signed neg a
  have hz : z.natAbs = a := by cases neg <;> simp [z, signed]
  have hp : z.natAbs.Coprime d := by rw [hz]; exact h
  have hn : decide (z < 0) = neg := by
    cases neg with
    | false => simp [z,signed]
    | true =>
      have hpos : 0 < a := Nat.pos_of_ne_zero (fun e => Bool.false_ne_true (hs e).symm)
      simp [z,signed,hpos]
  exact ⟨Rat.mk' z d hd hp, by simp only [Field.code, Input.ratCode, hz, hn]⟩

private theorem to_rationals (fs : List Field) (h : ∀ f ∈ fs, f.reduced) :
    ∃ qs : List ℚ, qs.length = fs.length ∧ qs.flatMap Input.ratCode = fs.flatMap Field.code := by
  induction fs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨q,hq⟩ := f.rational (h _ (List.mem_cons_self ..))
    obtain ⟨qs,hl,he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨q :: qs, congrArg Nat.succ hl, by simp only [List.flatMap_cons, hq, he]⟩

private theorem list_to_vector (d : ℕ) (xs : List ℚ) (h : xs.length = d) :
    ∃ a : Fin d → ℚ, List.ofFn a = xs := by
  subst d
  exact ⟨xs.get,List.ofFn_get xs⟩

theorem canonical_layout (w : Word) :
    (∃ x : Input, decode4 w = some x) ↔
      ∃ d ≤ 4, ∃ fs : List Field, fs.length = 2*d ∧
        w = Input.natCode d ++ fs.flatMap Field.code ∧ ∀ f ∈ fs, f.reduced := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨rfl,hx⟩ := decode4_iff.mp h
    let qs := List.ofFn x.E.coeffs ++ List.ofFn x.init
    refine ⟨x.E.order, hx, qs.map Field.ofRat, ?_, ?_, ?_⟩
    · simp [qs,two_mul]
    · rw [List.flatMap_map]
      change x.encode = _ ++ qs.flatMap Input.ratCode
      rw [Input.encode, List.flatMap_append]
    · intro f hf
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hf
      exact q.reduced
  · rintro ⟨d,hd,fs,hl,rfl,hf⟩
    obtain ⟨qs,hq,he⟩ := to_rationals fs hf
    obtain ⟨a,ha⟩ := list_to_vector d (qs.take d) (by rw [List.length_take]; omega)
    obtain ⟨u,hu⟩ := list_to_vector d (qs.drop d) (by rw [List.length_drop]; omega)
    refine ⟨⟨⟨d,a⟩,u⟩,decode4_iff.mpr ⟨?_,hd⟩⟩
    simp only [Input.encode, ha, hu, ← List.flatMap_append, List.take_append_drop, he]

theorem passes_of_decode {w : Word} {x : Input} (h : decode4 w = some x) : Layout w := by
  obtain ⟨d,hd,fs,hl,he,_⟩ := (canonical_layout w).mp ⟨x,h⟩
  exact ⟨d,hd,fs,hl,he⟩

theorem reject_malformed {w : Word} (h : ¬Layout w) : RejectReason w := by
  apply decode4_reject
  cases he : decode4 w with
  | none => rfl
  | some x => exact (h (passes_of_decode he)).elim

/-- Every malformed word surviving the finite-state scan contains a
noncoprime numerator-denominator pair in every valid layout. -/
theorem malformed_has_unreduced {w : Word} (h : decode4 w = none) {d : ℕ} (hd : d ≤ 4)
    {fs : List Field} (hl : fs.length = 2*d)
    (he : w = Input.natCode d ++ fs.flatMap Field.code) :
    ∃ f ∈ fs, ¬ f.reduced := by
  by_contra! hf
  obtain ⟨x,hx⟩ := (canonical_layout w).mpr ⟨d,hd,fs,hl,he,hf⟩
  rw [h] at hx
  cases hx

/-- Running the filter before any decider correct on syntactically valid
words yields a total decider for the original language. -/
theorem orderFour_of_layout {L : Word → Prop} (h : InPPosSLP L)
    (hs : ∀ w, Layout w → (L w ↔ Positive4 w)) : OrderFourPositivityInPPosSLP := by
  have he : Positive4 = fun w => Layout w ∧ L w := by
    funext w
    apply propext
    constructor
    · intro hp
      obtain ⟨_,hx,_⟩ := (positive4_decode w).mp hp
      have hl := passes_of_decode hx
      exact ⟨hl,(hs w hl).mpr hp⟩
    · rintro ⟨hl,hL⟩
      exact (hs w hl).mp hL
  change InPPosSLP Positive4
  rw [he]
  exact (layout_filter posOracle).inter h

end Recurrence.Complexity.ParserMachine
