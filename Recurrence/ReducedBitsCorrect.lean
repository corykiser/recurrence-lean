import Recurrence.ReducedBits

/-!
# Correctness and progress of paired binary scans

Padding leaves each operand's value unchanged. The high-digit flags and
the last borrow decide whether to terminate, shift, or subtract and shift.
Every continuing round reduces the sum of two binary width bounds.
-/

namespace Recurrence.Complexity.ReducedBits
open ParserBits

private def pad : ℕ → Bits → Bits
  | 0, _ => []
  | n+1, x => low x :: pad n x.tail

private theorem pad_val {n : ℕ} {x : Bits} (hx : x.length ≤ n) : val (pad n x) = val x := by
  induction n generalizing x with
  | zero => have h : x = [] := by simpa using hx
            rw [h]; rfl
  | succ n ih =>
    rw [pad, val, ih (by rw [List.length_tail]; omega)]
    exact (expand _).symm

private def dropLow (b : Bool) (x : Bits) := if b then x.tail else x

private theorem selected (n : ℕ) (s : State) (x y : Bits) (m : Mode) :
    let cs := (sweep n s x y).2
    xs m cs = (match m with
      | .halfX => dropLow s.first (pad n x)
      | .subX => dropLow s.first (sub n s.xy x y).1
      | _ => pad n x) ∧
    ys m cs = (match m with
      | .halfY => dropLow s.first (pad n y)
      | .subY => dropLow s.first (sub n s.yx y x).1
      | _ => pad n y) := by
  induction n generalizing s x y with
  | zero => cases m <;> simp [sweep, xs, ys, dropLow, sub, pad]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih (scan s (low x) (low y)).1 x.tail y.tail
    cases m <;> cases h : s.first <;>
      simp [sweep, xs, ys, scan, select, dropLow, h, pad, sub, low] at hx hy ⊢ <;>
      exact ⟨hx,hy⟩

private theorem zero_expand (x : Bits) : (!low x && zero x.tail) = zero x := by
  cases x <;> rfl

private theorem higher_flags {n : ℕ} {x y : Bits} (hx : x.length ≤ n) (hy : y.length ≤ n)
    (s : State) (hs : s.first = false) :
    let t := (sweep n s x y).1
    t.xLow = s.xLow ∧ t.yLow = s.yLow ∧
    t.xRest = (s.xRest && zero x) ∧ t.yRest = (s.yRest && zero y) ∧
    t.xy = (sub n s.xy x y).2 := by
  induction n generalizing s x y with
  | zero =>
    have ex : x = [] := by simpa using hx
    have ey : y = [] := by simpa using hy
    simp [ex, ey, sweep, zero, sub]
  | succ n ih =>
    have h := ih (x := x.tail) (y := y.tail) (by rw [List.length_tail]; omega)
      (by rw [List.length_tail]; omega) (scan s (low x) (low y)).1 rfl
    simp only [sweep, sub, show x.headD false = low x from rfl,
      show y.headD false = low y from rfl]
    simpa only [scan, hs, Bool.false_or, Bool.false_eq_true, ite_false, Bool.and_assoc,
      zero_expand] using h

private theorem flags {n : ℕ} {x y : Bits} (hx : x.length ≤ n) (hy : y.length ≤ n) :
    let t := (sweep n start x y).1
    t.xLow = low x ∧ t.yLow = low y ∧
    t.xRest = zero x.tail ∧ t.yRest = zero y.tail ∧ t.xy = (sub n false x y).2 := by
  cases n with
  | zero =>
    have ex : x = [] := by simpa using hx
    have ey : y = [] := by simpa using hy
    subst x y
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n =>
    have h := higher_flags (n := n) (x := x.tail) (y := y.tail)
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
      (scan start (low x) (low y)).1 rfl
    simp only [sweep, sub, show x.headD false = low x from rfl,
      show y.headD false = low y from rfl]
    simpa only [scan, start, ite_true, Bool.true_or, Bool.true_and] using h

theorem finish_run (x y : Bits) :
    finish (run start x y).1 =
      if zero x then .inl (one y)
      else if zero y then .inl (one x)
      else if low x then
        if low y then .inr (if (sub (max x.length y.length) false x y).2 then .subY else .subX)
        else .inr .halfY
      else if low y then .inr .halfX
      else .inl false := by
  obtain ⟨hx,hy,hx',hy',hc⟩ :=
    flags (x := x) (y := y) (le_max_left _ _) (le_max_right _ _)
  rw [run, finish, hx, hy, hx', hy', hc, zero_expand, zero_expand]
  rfl

private theorem selected_values (x y : Bits) (m : Mode) :
    let cs := (run start x y).2
    let n := max x.length y.length
    val (xs m cs) = (match m with
      | .halfX => val x / 2
      | .subX => val (sub n false x y).1.tail
      | _ => val x) ∧
    val (ys m cs) = (match m with
      | .halfY => val y / 2
      | .subY => val (sub n false y x).1.tail
      | _ => val y) := by
  obtain ⟨hx,hy⟩ := selected (max x.length y.length) start x y m
  dsimp only [run]
  rw [hx,hy]
  cases m <;> simp only [dropLow, start, ite_true, half, pad_val (x := x) (le_max_left _ _),
    pad_val (x := y) (le_max_right _ _), and_self]

private def Improves (a b c d : ℕ) : Prop :=
  (Nat.Coprime c d ↔ Nat.Coprime a b) ∧
  ∀ p q : ℕ, a < 2^p → b < 2^q →
    ∃ p' q' : ℕ, c < 2^p' ∧ d < 2^q' ∧ p'+q'<p+q

private theorem Improves.swap {a b c d : ℕ} (h : Improves a b c d) : Improves b a d c := by
  refine ⟨Nat.coprime_comm.trans (h.1.trans Nat.coprime_comm), ?_⟩
  intro p q hp hq
  obtain ⟨i,j,hi,hj,hij⟩ := h.2 q p hq hp
  exact ⟨j,i,hj,hi,by omega⟩

private theorem coprime_two (n : ℕ) : Nat.Coprime 2 n ↔ n % 2 = 1 := by
  rw [Nat.Coprime, Nat.gcd_rec]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> rw [h] <;> decide

private theorem both_even {a b : ℕ} (ha : a % 2 ≠ 1) (hb : b % 2 ≠ 1) :
    ¬ Nat.Coprime a b := by
  intro h
  rw [show a = 2 * (a/2) by omega, Nat.coprime_mul_iff_left, coprime_two] at h
  exact hb h.1

private theorem shift {a b c : ℕ} (ha : a ≠ 0) (hb : b % 2 = 1) (hc : c % 2 ≠ 1)
    (hle : c ≤ a) (hg : Nat.Coprime c b ↔ Nat.Coprime a b) :
    Improves a b (c / 2) b := by
  constructor
  · have h := Nat.coprime_mul_iff_left (m := 2) (n := c/2) (k := b)
    rw [show 2 * (c/2) = c by omega, coprime_two, and_iff_right hb] at h
    exact h.symm.trans hg
  intro p q hp hq
  cases p with
  | zero => rw [pow_zero] at hp; omega
  | succ p =>
    rw [pow_succ] at hp
    exact ⟨p,q,by omega,hq,by omega⟩

private theorem progress (x y : Bits) :
    match finish (run start x y).1 with
    | .inl b => b = true ↔ Nat.Coprime (val x) (val y)
    | .inr m => Improves (val x) (val y)
        (val (xs m (run start x y).2)) (val (ys m (run start x y).2)) := by
  rw [finish_run]
  by_cases zx : zero x = true
  · rw [ite_eq_left zx]
    dsimp only
    rw [one_iff, (zero_iff _).mp zx, Nat.coprime_zero_left]
  rw [ite_eq_right zx]
  by_cases zy : zero y = true
  · rw [ite_eq_left zy]
    dsimp only
    rw [one_iff, (zero_iff _).mp zy, Nat.coprime_zero_right]
  rw [ite_eq_right zy]
  have nx := mt (zero_iff _).mpr zx
  have ny := mt (zero_iff _).mpr zy
  have wx : x.length ≤ max x.length y.length := le_max_left _ _
  have wy : y.length ≤ max x.length y.length := le_max_right _ _
  by_cases px : low x = true
  · rw [ite_eq_left px]
    have ox := (parity x).mp px
    by_cases py : low y = true
    · rw [ite_eq_left py]
      have oy := (parity y).mp py
      by_cases lt : val x < val y
      · rw [ite_eq_left ((sub_compare wx wy).mpr lt)]
        dsimp only
        obtain ⟨hu,hv⟩ := selected_values x y .subY
        rw [hu,hv]
        dsimp only
        rw [sub_value wy wx lt.le]
        exact (shift ny ox (by omega) (Nat.sub_le _ _) (Nat.coprime_sub_self_left lt.le)).swap
      · rw [ite_eq_right (mt (sub_compare wx wy).mp lt)]
        dsimp only
        obtain ⟨hu,hv⟩ := selected_values x y .subX
        rw [hu,hv]
        dsimp only
        rw [sub_value wx wy (le_of_not_gt lt)]
        exact shift nx oy (by omega) (Nat.sub_le _ _) (Nat.coprime_sub_self_left (le_of_not_gt lt))
    · rw [ite_eq_right py]
      dsimp only
      obtain ⟨hu,hv⟩ := selected_values x y .halfY
      rw [hu,hv]
      exact (shift ny ox (mt (parity y).mpr py) le_rfl Iff.rfl).swap
  · rw [ite_eq_right px]
    have ex := mt (parity x).mpr px
    by_cases py : low y = true
    · rw [ite_eq_left py]
      dsimp only
      obtain ⟨hu,hv⟩ := selected_values x y .halfX
      rw [hu,hv]
      exact shift nx ((parity y).mp py) ex le_rfl Iff.rfl
    · rw [ite_eq_right py]
      exact ⟨fun h => (Bool.false_ne_true h).elim, fun h =>
        (both_even ex (mt (parity y).mpr py) h).elim⟩

/-- Termination decides coprimality. Continuation preserves it without
increasing the padded width, and strictly decreases the binary measure. -/
theorem correct (x y : List Bool) :
    let h := run start x y
    match finish h.1 with
    | .inl b => b = true ↔ Nat.Coprime (val x) (val y)
    | .inr m =>
      let u := xs m h.2
      let v := ys m h.2
      (Nat.Coprime (val u) (val v) ↔ Nat.Coprime (val x) (val y)) ∧
      max u.length v.length ≤ max x.length y.length ∧
      ∀ p q : ℕ, val x < 2^p → val y < 2^q →
        ∃ p' q' : ℕ, val u < 2^p' ∧ val v < 2^q' ∧ p'+q'<p+q := by
  have h := progress x y
  dsimp only
  cases he : finish (run start x y).1 with
  | inl b => rw [he] at h; exact h
  | inr m =>
    rw [he] at h
    dsimp only at h ⊢
    refine ⟨h.1, ?_, h.2⟩
    rw [← run_length start x y]
    exact max_le (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)

end Recurrence.Complexity.ReducedBits
