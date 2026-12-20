import Recurrence.Finite

/-!
# A polynomial query bound for the finite search

The first projection of the instrumented search is the original Boolean query.
The second projection charges the eager traversal of the same covers, including
both orientations. It counts the sign comparisons in the signed and directed
blocks, endpoint and pivot gap tests, edge probes in the actual pivot traces,
and one unit per monotone call. At the outermost level it charges one unit per
prefix call as well. Duplicate tests are charged each time.

This model treats the covers as supplied data. It excludes their construction,
the internal cost of the real-valued tests and ordinary index arithmetic.
-/

noncomputable section
namespace Recurrence.SearchCost
open RealModes Records Search ArcCover Compression ShortArc Pieces Bisect

/-- Traverse the whole list, charging even the suffix after the first success. -/
def scan {X : Type} (xs : List X) (f : X → Bool × ℕ) : Bool × ℕ :=
  (xs.any (fun x => (f x).1), (xs.map (fun x => (f x).2)).sum)

private theorem sum_le {X : Type} (xs : List X) (f : X → ℕ) (m k : ℕ)
    (len : xs.length ≤ m) (h : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ m * k := by
  refine le_trans (b := xs.length * k) ?_ (Nat.mul_le_mul_right _ len)
  clear len
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
      (h x (List.mem_cons_self ..))

private theorem scan_le {X : Type} (xs : List X) (f : X → Bool × ℕ) (m k : ℕ)
    (len : xs.length ≤ m) (h : ∀ x ∈ xs, (f x).2 ≤ k) :
    (scan xs f).2 ≤ m * k :=
  sum_le xs _ _ _ len h

/-- The bit parameter can be fixed once, at the original horizon. -/
theorem bits_le {n H t : ℕ} (h : n ≤ H) (hb : bits H ≤ t) : bits n ≤ t :=
  (bits_le_of_lt_two_pow (h.trans_lt (lt_two_pow_bits H))).trans hb

def piece (A D : ℕ → ℝ) (θ δ : ℝ) (weak : Bool) (p : Piece) : Bool × ℕ :=
  let f := localGap A D θ δ p
  let s := edgeSign (wronskian (weight p.last δ) f)
  let k := pivot s p.last
  (test weak (f 0) || test weak (f p.last) || (decide (k ≤ p.last) && test weak (f k)),
    (queries (probe s) p.last).length + 2 + if k ≤ p.last then 1 else 0)

theorem piece_answer (A D : ℕ → ℝ) (θ δ : ℝ) (weak : Bool) (p : Piece) :
    (piece A D θ δ weak p).1 = onPiece A D θ δ weak p := rfl

theorem piece_le (A D : ℕ → ℝ) (θ δ : ℝ) (weak : Bool) (p : Piece)
    {t : ℕ} (ht : bits p.last ≤ t) : (piece A D θ δ weak p).2 ≤ t + 3 := by
  let s := edgeSign (wronskian (weight p.last δ) (localGap A D θ δ p))
  have h := (pivot_cost s p.last).trans ht
  change (queries (probe s) p.last).length + 2 + (if pivot s p.last ≤ p.last then 1 else 0) ≤ _
  split <;> omega

def onProgression (a d : List Mode) (α β : ℝ) (weak : Bool) (r : Run) : Bool × ℕ :=
  let ps := computed (sample r.base r.step a) (sample r.base r.step d)
    (delta α r) r.count
  scan ps (piece (samples a r) (samples d r) (angle α β r) (delta α r) weak)

def runBound (M N t : ℕ) := 2 * (6 * M * N ^ 2 + 1) * (t + 3)

theorem progression_le (a d : List Mode) (α β : ℝ) (weak : Bool) (r : Run)
    {M N t : ℕ} (ha : rank a ≤ M) (hd : rank d ≤ N) (ht : bits r.count ≤ t) :
    (onProgression a d α β weak r).2 ≤ runBound M N t := by
  have cert := computed_good (sample r.base r.step a) (sample r.base r.step d)
    (delta α r) r.count
  apply scan_le
  · have h₁ := samples_budget a d r
    have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) (Nat.pow_le_pow_left hd 2)
    have h₃ : 6 * M * N ^ 2 = 2 * (3 * M * N ^ 2) := by ring
    have h₄ := cert.1
    unfold budget at h₁ h₄
    omega
  · intro p hp
    have h := (cert.2.1 p hp).2
    exact piece_le _ _ _ _ _ _ (bits_le (by omega : p.last ≤ r.count) ht)

def orientation (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Bool × ℕ :=
  let rs := scan (runsFor α β H) (onProgression a d α β weak)
  (test weak (evaluate a 0 / evaluate d 0 - phase α β 0) || rs.1, 1 + rs.2)

def sideBound (M N t : ℕ) := 1 + (t + 1) * runBound M N t

theorem orientation_le (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ)
    {M N t : ℕ} (ha : rank a ≤ M) (hd : rank d ≤ N) (ht : bits H ≤ t) :
    (orientation a d α β weak H).2 ≤ sideBound M N t := by
  apply Nat.add_le_add_left
  apply scan_le
  · by_cases h : H = 0
    · simp [runsFor, h]
    · rw [bits, ite_eq_right h, Nat.log2_eq_log_two] at ht
      exact (runsFor_bound α β H).trans (by omega)
  · intro r hr
    unfold runsFor at hr
    split at hr
    · rename_i h
      have hv := (ConstructRecords.runs_spec (ConstructRecords.realCmp_spec α β) h).2.2.1 r hr
      have h₁ := hv.2.2.2.1
      have h₂ := Nat.le_mul_of_pos_right r.count hv.1
      exact progression_le _ _ _ _ _ r ha hd (bits_le (by omega : r.count ≤ H) ht)
    · simp at hr

def monotone (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Bool × ℕ :=
  let l := orientation a d α β weak H
  let r := orientation a d (-α) (-β) weak H
  (if H = 0 then false else l.1 || r.1, 1 + if H = 0 then 0 else l.2 + r.2)

theorem monotone_answer (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    (monotone a d α β weak H).1 = monotoneQuery a d α β weak H := rfl

def monotoneBound (M N t : ℕ) := 1 + 2 * sideBound M N t

theorem monotone_le (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ)
    {M N t : ℕ} (ha : rank a ≤ M) (hd : rank d ≤ N) (ht : bits H ≤ t) :
    (monotone a d α β weak H).2 ≤ monotoneBound M N t := by
  have hl := orientation_le a d α β weak H ha hd ht
  have hr := orientation_le a d (-α) (-β) weak H ha hd ht
  simp only [monotone, monotoneBound]
  split <;> omega

/-- A nonempty amplitude or ratio scan, using precisely the blocks from
`Blocks.prefixQuery`. No scan is charged on an empty prefix. -/
def onBlocks (ms : List Mode) (H : ℕ) (f : Piece → Bool × ℕ) : Bool × ℕ :=
  let c := scan (Blocks.blocks ms (H-1)) f
  (if H = 0 then false else c.1, if H = 0 then 0 else c.2)

private theorem onBlocks_le (ms : List Mode) (H : ℕ) (f : Piece → Bool × ℕ) (m k : ℕ)
    (hlen : 2 * rank ms + 1 ≤ m)
    (h : ∀ p : Piece, p.last + 1 ≤ H → (f p).2 ≤ k) :
    (onBlocks ms H f).2 ≤ m * k := by
  by_cases hH : H = 0
  · simp [onBlocks, hH]
  simp only [onBlocks, ite_eq_right hH]
  apply scan_le
  · exact (Blocks.blocks_length _ _).trans (by omega)
  · intro p hp
    have cert := SignCover.blocks_spec ms (H-1)
    have hl := (cert.2.1 p hp).1
    exact h p (by omega)

/-- A branch costs one sign comparison plus the chosen continuation. -/
def branch (P : Prop) [Decidable P] (l r : Bool × ℕ) : Bool × ℕ :=
  (if P then l.1 else r.1, 1 + if P then l.2 else r.2)

private theorem branch_le (P : Prop) [Decidable P] (l r : Bool × ℕ) {k : ℕ}
    (hl : l.2 ≤ k) (hr : r.2 ≤ k) : (branch P l r).2 ≤ 1 + k := by
  simp only [branch]
  split <;> omega

def directed (a d : List Mode) (α β : ℝ) (weak : Bool) (p : Piece) : Bool × ℕ :=
  let a' := sample p.start 1 a
  let d' := sample p.start 1 d
  let β' := β - p.start * α
  branch (0 ≤ evaluate (comparisonModes a d) p.start)
    (monotone a' d' α β' weak (p.last+1))
    (monotone (sample p.last (-1) a') (sample p.last (-1) d')
      (-α) (β' - p.last * α) weak (p.last+1))

def ratio (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Bool × ℕ :=
  onBlocks (comparisonModes a d) H (directed a d α β weak)

def ratioBound (M N t : ℕ) := (4 * M * N + 1) * (1 + monotoneBound M N t)

theorem ratio_le (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ)
    {M N t : ℕ} (ha : rank a ≤ M) (hd : rank d ≤ N) (ht : bits H ≤ t) :
    (ratio a d α β weak H).2 ≤ ratioBound M N t := by
  apply onBlocks_le
  · have r := (comparison_rank a d).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hd)
    rw [mul_assoc] at r
    rw [mul_assoc]
    omega
  · intro p hp
    have h₁ := (sample_rank p.start 1 a).trans ha
    have h₂ := (sample_rank p.start 1 d).trans hd
    apply branch_le
    · exact monotone_le _ _ _ _ _ _ h₁ h₂ (bits_le hp ht)
    · exact monotone_le _ _ _ _ _ _ ((sample_rank _ _ _).trans h₁)
        ((sample_rank _ _ _).trans h₂) (bits_le hp ht)

def signed (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Bool × ℕ :=
  branch (0 < evaluate b 0)
    (ratio a b α β weak H)
    (branch (evaluate b 0 < 0)
      (ratio a (product (constant (-1)) b) α (β + 1/2) weak H)
      (ratio (a ++ constant 1) (constant 1) 0 0 weak H))

theorem signed_le (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ)
    {M N t : ℕ} (ha : rank a + 1 ≤ M) (hb : rank b + 1 ≤ N) (ht : bits H ≤ t) :
    (signed a b α β weak H).2 ≤ 2 + ratioBound M N t := by
  rw [show 2 = 1 + 1 by rfl, Nat.add_assoc]
  apply branch_le
  · exact (ratio_le a b α β weak H (by omega : rank a ≤ M)
      (by omega : rank b ≤ N) ht).trans (Nat.le_add_left _ _)
  · apply branch_le
    · have h := product_rank (constant (-1)) b
      rw [constant_rank, one_mul] at h
      exact ratio_le _ _ _ _ _ _ (by omega) (h.trans (by omega)) ht
    · exact ratio_le _ _ _ _ _ _ (by rw [rank_append, constant_rank]; exact ha)
        (by rw [constant_rank]; omega) ht

def measuredQuery (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Bool × ℕ :=
  onBlocks b H fun p =>
    signed (sample p.start 1 a) (sample p.start 1 b) α (β - p.start * α) weak (p.last+1)

private theorem onBlocks_answer (ms : List Mode) (H : ℕ) (f : Piece → Bool × ℕ)
    (g : Piece → Bool) (he : ∀ p, (f p).1 = g p) :
    (onBlocks ms H f).1 = Blocks.scan ms H g :=
  congrArg (Blocks.scan ms H) (show (fun p => (f p).1) = g from funext he)

private theorem directed_answer (a d : List Mode) (α β : ℝ) (weak : Bool) (p : Piece) :
    (directed a d α β weak p).1 = Blocks.ratioBlock monotoneQuery a d α β weak p := by
  simp only [directed, branch, Blocks.ratioBlock, monotone_answer]

private theorem ratio_answer (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    (ratio a d α β weak H).1 = Blocks.ratioQuery monotoneQuery a d α β weak H :=
  onBlocks_answer (comparisonModes a d) H _ _ (directed_answer a d α β weak)

private theorem signed_answer (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    (signed a b α β weak H).1 = Blocks.signedQuery monotoneQuery a b α β weak H := by
  simp only [signed, branch, Blocks.signedQuery, ratio_answer]

/-- Erasing the charges recovers the original instantiated query. -/
theorem query_answer (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    (measuredQuery a b α β weak H).1 = Finite.query a b α β weak H :=
  onBlocks_answer b H
    (fun p => signed (sample p.start 1 a) (sample p.start 1 b) α (β - p.start * α) weak (p.last+1))
    (Blocks.amplitudeBlock monotoneQuery a b α β weak)
    (fun p => signed_answer _ _ _ _ _ (p.last+1))

def prefixBound (A B t : ℕ) := (2 * B + 1) * (2 + ratioBound (A+1) (B+1) t)

theorem prefix_le (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ)
    {t : ℕ} (ht : bits H ≤ t) :
    (measuredQuery a b α β weak H).2 ≤ prefixBound (rank a) (rank b) t := by
  apply onBlocks_le _ _ _ _ _ le_rfl
  intro p hp
  exact signed_le _ _ _ _ _ _ (Nat.succ_le_succ (sample_rank p.start 1 a))
    (Nat.succ_le_succ (sample_rank p.start 1 b)) (bits_le hp ht)

/-- Sum over the *actual adaptive trace* of the outer bisection. -/
def firstCost (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : ℕ :=
  ((queries (Finite.query a b α β weak) H).map fun n =>
    1 + (measuredQuery a b α β weak n).2).sum

def firstBound (A B t : ℕ) := t * (1 + prefixBound A B t)

/-- The combined cost is polynomial in the original ranks and binary horizon,
without restrictions on the amplitudes, phases, strictness or horizon. -/
theorem firstCost_le (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    firstCost a b α β weak H ≤ firstBound (rank a) (rank b) (bits H) := by
  apply sum_le _ _ _ _ (queries_length_le _ _)
  intro n hn
  exact Nat.add_le_add_left (prefix_le a b α β weak n
    (bits_le (query_in_range hn).2 le_rfl)) _

private theorem factor (a b x : ℕ) (hp : 0 < x) : a + b * x ≤ (a + b) * x := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _

theorem firstBound_le (A B t : ℕ) :
    firstBound A B t ≤ 885 * (A+1)^2 * (B+1)^4 * (t+1)^3 := by
  let x := A+1
  let y := B+1
  let z := t+1
  have hx : 0 < x := Nat.succ_pos _
  have hy : 0 < y := Nat.succ_pos _
  have hz : 0 < z := Nat.succ_pos _
  have hr : runBound x y t ≤ 42 * (x*y^2*z) := by
    unfold runBound
    rw [Nat.add_comm (6*x*y^2), Nat.mul_assoc 6]
    calc
      _ ≤ 2 * (7 * (x*y^2)) * (3*z) := by
        gcongr
        · exact factor 1 6 _ (by positivity)
        · omega
      _ = _ := by ring
  have hs : sideBound x y t ≤ 43 * (x*y^2*z^2) := by
    unfold sideBound
    calc
      _ ≤ 1 + z * (42 * (x*y^2*z)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
      _ = 1 + 42 * (x*y^2*z^2) := by ring
      _ ≤ _ := factor 1 42 _ (by positivity)
  have hm : 1 + monotoneBound x y t ≤ 88 * (x*y^2*z^2) := by
    unfold monotoneBound
    rw [← Nat.add_assoc]
    calc
      _ ≤ 2 + 2 * (43 * (x*y^2*z^2)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _
      _ = 2 + 86 * (x*y^2*z^2) := by ring
      _ ≤ _ := factor 2 86 _ (by positivity)
  have hq : 2 + ratioBound x y t ≤ 442 * (x^2*y^3*z^2) := by
    unfold ratioBound
    rw [Nat.add_comm (4*x*y), Nat.mul_assoc 4]
    calc
      _ ≤ 2 + (5 * (x*y)) * (88 * (x*y^2*z^2)) :=
        Nat.add_le_add_left (Nat.mul_le_mul (factor 1 4 _ (by positivity)) hm) _
      _ = 2 + 440 * (x^2*y^3*z^2) := by ring
      _ ≤ _ := factor 2 440 _ (by positivity)
  have hp : 1 + prefixBound A B t ≤ 885 * (x^2*y^4*z^2) := by
    unfold prefixBound
    calc
      _ ≤ 1 + (2 * y) * (442 * (x^2*y^3*z^2)) :=
        Nat.add_le_add_left (Nat.mul_le_mul (by omega) hq) _
      _ = 1 + 884 * (x^2*y^4*z^2) := by ring
      _ ≤ _ := factor 1 884 _ (by positivity)
  calc
    _ ≤ z * (885 * (x^2*y^4*z^2)) := Nat.mul_le_mul (Nat.le_succ t) hp
    _ = 885 * x^2 * y^4 * z^3 := by ring

/-- A separable polynomial bound in the two formal ranks and horizon bit length. -/
theorem firstCost_polynomial (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    firstCost a b α β weak H ≤ 885 * (rank a + 1)^2 * (rank b + 1)^4 * (bits H + 1)^3 :=
  (firstCost_le a b α β weak H).trans (firstBound_le _ _ _)

/-- Instrument bisection with the charge of each measured query on its trace.
The trace and the result are projections of the same bisection run. -/
def measuredFirst (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Option ℕ × ℕ :=
  let q := measuredQuery a b α β weak
  let ask := fun n => (q n).1
  (Bisect.first ask H, ((queries ask H).map fun n => 1 + (q n).2).sum)

theorem measuredFirst_eq (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    measuredFirst a b α β weak H = (Finite.first a b α β weak H, firstCost a b α β weak H) := by
  have h : (fun n => (measuredQuery a b α β weak n).1) = Finite.query a b α β weak :=
    funext (query_answer a b α β weak)
  dsimp only [measuredFirst]
  rw [h]
  rfl

/-- The same computation returns the correct least violation, or certifies
absence, within the stated polynomial query budget. -/
theorem measuredFirst_spec (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    let result := measuredFirst a b α β weak H
    (match result.1 with
      | none => ∀ i < H, ¬Hit weak (Finite.value a b α β i)
      | some i => i < H ∧ Hit weak (Finite.value a b α β i) ∧
          ∀ j < i, ¬Hit weak (Finite.value a b α β j)) ∧
    result.2 ≤ 885 * (rank a + 1)^2 * (rank b + 1)^4 * (bits H + 1)^3 := by
  rw [measuredFirst_eq]
  exact ⟨Finite.first_spec a b α β weak H, firstCost_polynomial a b α β weak H⟩

end Recurrence.SearchCost
