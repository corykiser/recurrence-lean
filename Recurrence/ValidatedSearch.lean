import Recurrence.ConcreteBounds
import Recurrence.ParserHorizon
import Recurrence.ReducedPair
import Recurrence.ReducedWrapperTime

/-!
# Canonical inputs for the two bounded decision problems

The validator handles arbitrary bit strings in quadratic time and restores
accepted inputs. Consequently a search machine only needs to satisfy its
time and correctness specifications on canonical encodings. The filtered
and ordinary prefixes have different requirements on exceptional spectra.
-/
namespace Recurrence.Complexity.ParserMachine

/-- The control table is independent of the word and of the oracle. Every
accepted word is returned with both scratch stacks empty. -/
theorem valid_quadratic :
    ∃ (Q : Type) (_ : Fintype Q) (A : Machine Q), ∀ (O : Word → Prop) (w : Word),
      ∃ n b u, Runs O A A.start (Tapes.start w) n b u ∧
        n ≤ 257*(w.length+2)^2 ∧ (b = true ↔ Valid w) ∧
          (b = true → u = Tapes.start w) := by
  obtain ⟨hF⟩ := prefixed.finite
  refine ⟨_,?_,ReducedWrapper.validator Reduced.machine,fun O w =>
    ReducedWrapper.validator_cost (Reduced.checksPair O) w⟩
  exact inferInstance

theorem valid_inOracleP (O : Word → Prop) : InOracleP O Valid :=
  (Reduced.valid_filter O).inOracleP

/-- Characterize the remaining bit-machine problem on canonical inputs. -/
theorem prefix4_iff_searchesValid :
    InPPosSLP Prefix4 ↔
      ∃ (Q : Type) (_ : Fintype Q) (B : Machine Q) (j : ℕ), SearchesValid B j := by
  constructor
  · rintro ⟨Q,hQ,B,j,h⟩
    refine ⟨Q,hQ,B,j,fun H x hd => ?_⟩
    obtain ⟨n,b,u,hr,ht,hb⟩ := h (Input.natCode H ++ x.encode)
    exact ⟨n,b,u,hr,ht,hb.trans ((prefix4_query_iff x H).trans (and_iff_right hd)),by simp⟩
  · rintro ⟨Q,hQ,B,j,h⟩
    exact Reduced.prefix4_of_solver h

theorem orderFour_of_searchesValid {Q : Type} [Fintype Q] {B : Machine Q} {j : ℕ}
    (h : SearchesValid B j) : OrderFourPositivityInPPosSLP :=
  orderFour_of_finite_prefix (Reduced.prefix4_of_solver h)

/-- For the ordinary prefix there is no spectral side condition. -/
theorem ordinaryPrefix4_query_iff (x : Input) (H : ℕ) :
    OrdinaryPrefix4 (Input.natCode H ++ x.encode) ↔
      x.E.order ≤ 4 ∧ ∀ i < H, ¬posOracle (TermCircuit.query x i) := by
  simp only [ordinaryPrefix4_iff, TermCircuit.query_spec, not_lt]
  constructor
  · rintro ⟨y,he,h⟩
    exact Input.encode_injective he ▸ h
  · exact fun h => ⟨x,rfl,h⟩

def SearchesOrdinaryValid {Q : Type} (B : Machine Q) (j : ℕ) : Prop :=
  ∀ (H : ℕ) (x : Input), x.E.order ≤ 4 →
    Stage posOracle B j (Input.natCode H ++ x.encode)
      (∀ i < H, ¬posOracle (TermCircuit.query x i)) false

theorem SearchesOrdinaryValid.on_valid {Q : Type} {B : Machine Q} {j : ℕ}
    (h : SearchesOrdinaryValid B j) (w : Word) (hv : Valid w) :
    Stage posOracle B j w (OrdinaryPrefix4 w) false := by
  obtain ⟨H,x,hx⟩ := hv
  obtain ⟨rfl,hd⟩ := decodeHorizon4_iff.mp hx
  exact (h H x hd).congr ((ordinaryPrefix4_query_iff x H).trans (and_iff_right hd)).symm

theorem ordinaryPrefix4_of_solver {Q : Type} [Fintype Q] {B : Machine Q} {j : ℕ}
    (h : SearchesOrdinaryValid B j) : InPPosSLP OrdinaryPrefix4 := by
  have sub : ∀ w : Word, OrdinaryPrefix4 w → Valid w := by
    rintro w ⟨H,x,hx,_⟩
    exact ⟨H,x,hx⟩
  obtain ⟨S,hS,D,i,hd⟩ := after_filter (Reduced.valid_filter posOracle) sub h.on_valid
  refine ⟨S,hS,D,i,fun w => ?_⟩
  obtain ⟨n,b,t,hr,ht,he,_⟩ := hd w
  exact ⟨n,b,t,hr,ht,he⟩

theorem ordinaryPrefix4_iff_searchesOrdinaryValid :
    InPPosSLP OrdinaryPrefix4 ↔
      ∃ (Q : Type) (_ : Fintype Q) (B : Machine Q) (j : ℕ), SearchesOrdinaryValid B j := by
  constructor
  · rintro ⟨Q,hQ,B,j,h⟩
    refine ⟨Q,hQ,B,j,fun H x hd => ?_⟩
    obtain ⟨n,b,u,hr,ht,hb⟩ := h (Input.natCode H ++ x.encode)
    exact ⟨n,b,u,hr,ht,hb.trans ((ordinaryPrefix4_query_iff x H).trans
      (and_iff_right hd)),by simp⟩
  · rintro ⟨Q,hQ,B,j,h⟩
    exact ordinaryPrefix4_of_solver h

theorem orderFour_of_searchesOrdinaryValid {Q : Type} [Fintype Q]
    {B : Machine Q} {j : ℕ} (h : SearchesOrdinaryValid B j) :
    OrderFourPositivityInPPosSLP :=
  orderFour_of_ordinary_prefix (ordinaryPrefix4_of_solver h)

end Recurrence.Complexity.ParserMachine
