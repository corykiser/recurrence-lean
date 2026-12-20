import Recurrence.ParserMachine
import Recurrence.HorizonReduction

/-!
# Validating the finite-search input

The first, unconditional filter reads the horizon and all syntactic fields
in exactly twice the word length plus two steps. Only a coprimality machine
on these words is required to finish validation. A separate finite search
machine can then rely on a canonical input. Neither of the latter two
machines needs to halt outside its promise.
-/

namespace Recurrence.Complexity.ParserMachine

def Framed (w : Word) : Prop :=
  ∃ (H : ℕ) (v : Word), w = Input.natCode H ++ v ∧ Layout v

def Valid (w : Word) : Prop :=
  ∃ (H : ℕ) (x : Input), decodeHorizon4 w = some (H,x)

def prefixed := Reader.number true reader

theorem prefixed_spec (w : Word) : prefixed.accepts w ↔ Framed w := by
  simp only [prefixed, Reader.number_spec, reader_spec, Framed, imp_true_iff, true_and]

theorem prefixed_runs (O : Word → Prop) (w : Word) :
    ∃ b, Runs O prefixed.machine prefixed.machine.start (Tapes.start w) (2*w.length+2)
      b (Tapes.start w) ∧ (b = true ↔ Framed w) :=
  ⟨_, prefixed.machine_runs O w, prefixed_spec w⟩

theorem prefixed_filter (O : Word → Prop) : FiltersInOracleP O Framed := by
  have h : Framed = prefixed.accepts := funext fun w => propext (prefixed_spec w).symm
  rw [h]
  exact prefixed.filters O

theorem valid_prefixed (H : ℕ) (v : Word) :
    Valid (Input.natCode H ++ v) ↔ ∃ x, decode4 v = some x := by
  constructor
  · rintro ⟨K,x,hx⟩
    obtain ⟨he,hd⟩ := decodeHorizon4_iff.mp hx
    obtain ⟨rfl,hv⟩ := Input.natCode_cancel he
    exact ⟨x,decode4_iff.mpr ⟨hv.symm,hd⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨rfl,hd⟩ := decode4_iff.mp hx
    exact ⟨H,x,decodeHorizon4_iff.mpr ⟨rfl,hd⟩⟩

theorem Valid.framed {w : Word} (h : Valid w) : Framed w := by
  obtain ⟨H,x,hx⟩ := h
  obtain ⟨rfl,hd⟩ := decodeHorizon4_iff.mp hx
  exact ⟨H,x.encode,rfl,passes_of_decode (decode4_iff.mpr ⟨rfl,hd⟩)⟩

/-- A polynomial-time run on one word. Only a filter needs to restore the
word and both scratch stacks before handing off to the next stage. -/
def Stage {Q : Type} (O : Word → Prop) (M : Machine Q) (k : ℕ) (w : Word) (P : Prop)
    (restore : Bool) : Prop :=
  ∃ n b t, Runs O M M.start (Tapes.start w) n b t ∧ n ≤ (w.length + 2)^k ∧
    (b = true ↔ P) ∧ (restore = true → b = true → t = Tapes.start w)

theorem Stage.congr {Q : Type} {O : Word → Prop} {M : Machine Q} {k : ℕ} {w : Word}
    {P P' : Prop} {restore : Bool} (h : Stage O M k w P restore) (he : P ↔ P') :
    Stage O M k w P' restore := by
  rw [← he]
  exact h

/-- Sequential composition with no obligation on the second machine outside
the first machine's accepted set. -/
theorem after_filter {O V L : Word → Prop} {Q : Type} [Fintype Q]
    {M : Machine Q} {k : ℕ} {restore : Bool}
    (hf : FiltersInOracleP O V) (hsub : ∀ w, L w → V w)
    (hs : ∀ w, V w → Stage O M k w (L w) restore) :
    ∃ (S : Type) (_ : Fintype S) (D : Machine S) (j : ℕ),
      ∀ w, Stage O D j w (L w) restore := by
  obtain ⟨R,hR,A,i,ha⟩ := hf
  refine ⟨R ⊕ Q,inferInstance,A.chain M,chainDegree i k,fun w => ?_⟩
  obtain ⟨n,b,t,run,time,spec,clean⟩ := ha w
  cases b with
  | false =>
    have hn : ¬ L w := fun h => Bool.false_ne_true (spec.mpr (hsub _ h))
    refine ⟨_,_,_,Machine.chain_reject M run,?_,by simp [hn], by simp⟩
    exact time.trans (Nat.pow_le_pow_right (by omega) (by unfold chainDegree; omega))
  | true =>
    rw [clean rfl] at run
    obtain ⟨m,c,u,run',time',spec',clean'⟩ := hs w (spec.mp rfl)
    exact ⟨_,_,_,Machine.chain_accept run run',chain_time time run.input_length time',
      spec',clean'⟩

/-- This stage only has to check pairwise numerator-denominator coprimality.
The word has a canonical header, signs, digits and nonzero denominators. -/
def ChecksReduced {Q : Type} (O : Word → Prop) (A : Machine Q) (k : ℕ) : Prop :=
  ∀ (H d : ℕ) (fs : List Field), d ≤ 4 → fs.length = 2*d →
    Stage O A k (Input.natCode H ++ (Input.natCode d ++ fs.flatMap Field.code))
      (∀ f ∈ fs, f.reduced) true

theorem ChecksReduced.on_framed {Q : Type} {O : Word → Prop} {A : Machine Q} {k : ℕ}
    (h : ChecksReduced O A k) (w : Word) (hw : Framed w) :
    Stage O A k w (Valid w) true := by
  obtain ⟨H,v,rfl,hv⟩ := hw
  by_cases he : ∃ x : Input, decode4 v = some x
  · have hy := (valid_prefixed H v).mpr he
    obtain ⟨d,hd,fs,hl,rfl,hr⟩ := (canonical_layout v).mp he
    exact (h H d fs hd hl).congr ⟨fun _ => hy,fun _ => hr⟩
  · have hn : ¬Valid (Input.natCode H ++ v) := fun g => he ((valid_prefixed H v).mp g)
    obtain ⟨d,hd,fs,hl,rfl⟩ := hv
    have hb : ¬∀ f ∈ fs, f.reduced := fun g =>
      he ((canonical_layout _).mpr ⟨d,hd,fs,hl,rfl,g⟩)
    exact (h H d fs hd hl).congr ⟨fun g => (hb g).elim,fun g => (hn g).elim⟩

theorem ChecksReduced.valid_filter {Q : Type} [Fintype Q] {O : Word → Prop}
    {A : Machine Q} {k : ℕ} (h : ChecksReduced O A k) :
    FiltersInOracleP O Valid := by
  obtain ⟨S,hS,D,j,hd⟩ := after_filter (prefixed_filter O) (L := Valid)
    (fun _ => Valid.framed) h.on_framed
  refine ⟨S,hS,D,j,fun w => ?_⟩
  obtain ⟨n,b,t,hr,ht,hs,hc⟩ := hd w
  exact ⟨n,b,t,hr,ht,hs,hc rfl⟩

/-- The finite algorithm only runs on a valid encoding. It still has to
check the spectral branch and every required sign. -/
def SearchesValid {R : Type} (B : Machine R) (j : ℕ) : Prop :=
  ∀ (H : ℕ) (x : Input), x.E.order ≤ 4 →
    Stage posOracle B j (Input.natCode H ++ x.encode)
      (Admissible x ∧ ∀ i < H, ¬posOracle (TermCircuit.query x i)) false

theorem SearchesValid.on_valid {R : Type} {B : Machine R} {j : ℕ} (h : SearchesValid B j)
    (w : Word) (hv : Valid w) : Stage posOracle B j w (Prefix4 w) false := by
  obtain ⟨H,x,hx⟩ := hv
  obtain ⟨rfl,hd⟩ := decodeHorizon4_iff.mp hx
  exact (h H x hd).congr ((prefix4_query_iff x H).trans (and_iff_right hd)).symm

theorem prefix4_of_valid {Q R : Type} [Fintype Q] [Fintype R]
    {A : Machine Q} {B : Machine R} {k j : ℕ}
    (hc : ChecksReduced posOracle A k) (hs : SearchesValid B j) :
    InPPosSLP Prefix4 := by
  have sub : ∀ w : Word, Prefix4 w → Valid w := by
    rintro w ⟨H,x,hx,_⟩
    exact ⟨H,x,hx⟩
  obtain ⟨S,hS,D,i,hd⟩ := after_filter hc.valid_filter sub hs.on_valid
  refine ⟨S,hS,D,i,fun w => ?_⟩
  obtain ⟨n,b,t,hr,ht,he,_⟩ := hd w
  exact ⟨n,b,t,hr,ht,he⟩

/-- The remaining tasks in this reduction are a uniform analytic bound,
the arithmetic-only validation machine and the valid-input finite solver. -/
theorem orderFour_of_valid_prefix {Q R : Type} [Fintype Q] [Fintype R]
    {A : Machine Q} {B : Machine R} {k j : ℕ} (hv : ViolationBound4)
    (hc : ChecksReduced posOracle A k) (hs : SearchesValid B j) :
    OrderFourPositivityInPPosSLP :=
  orderFour_of_prefix hv (prefix4_of_valid hc hs)

end Recurrence.Complexity.ParserMachine
