import Recurrence.ReducedWrapper

/-!
# Quadratic time for a complete validating filter

The syntax pass and the arithmetic pass both restore their input on
acceptance. The exact cost of scanning and restoring the original word
is included on malformed inputs as well.
-/
namespace Recurrence.Complexity.ParserMachine

namespace ReducedWrapper
variable {Q : Type} {A : Machine Q} {O : Word → Prop} {k : ℕ}

private theorem framed_cost (h : ChecksPair O A k) (w : Word) (hw : Framed w) :
    ∃ n b u, Runs O (machine A) (machine A).start (Tapes.start w) n b u ∧
      n ≤ 2^(k+4)*(w.length+2)^2 ∧ (b = true ↔ Valid w) ∧ (b = true → u = Tapes.start w) := by
  obtain ⟨n,b,u,hr,_,hb,hu⟩ := h.reduced.on_framed w hw
  refine ⟨n,b,u,hr,?_,hb,hu rfl⟩
  obtain ⟨H,_,rfl,d,hd,fs,hl,rfl⟩ := hw
  obtain ⟨m,_,_,hr',hm,_⟩ := check_cost h H d fs hd hl
  rw [(hr.deterministic hr').1]
  exact hm

/-- One fixed machine checks both framing and arithmetic validity. -/
def validator (A : Machine Q) : Machine ((prefixed.State ⊕ Bool) ⊕ (Phase ⊕ Q)) :=
  prefixed.machine.chain (machine A)

theorem validator_cost (h : ChecksPair O A k) (w : Word) :
    ∃ n b u, Runs O (validator A) (validator A).start (Tapes.start w) n b u ∧
      n ≤ (2^(k+4)+1)*(w.length+2)^2 ∧ (b = true ↔ Valid w) ∧
        (b = true → u = Tapes.start w) := by
  obtain ⟨b,hr,hb⟩ := prefixed_runs O w
  have ht : 2*w.length+2 ≤ (w.length+2)^2 := by nlinarith
  cases b with
  | false =>
    have hn : ¬ Valid w := fun hv => Bool.false_ne_true (hb.mpr hv.framed)
    refine ⟨_,_,_,Machine.chain_reject (machine A) hr,?_,by simp [hn],by simp⟩
    exact ht.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | true =>
    obtain ⟨m,c,u,hr',hm,hc,hu⟩ := framed_cost h w (hb.mp rfl)
    refine ⟨_,_,_,Machine.chain_accept hr hr',?_,hc,hu⟩
    rw [Nat.add_mul (2^(k+4)) 1, one_mul, Nat.add_comm (2*w.length+2)]
    exact Nat.add_le_add hm ht

end ReducedWrapper

end Recurrence.Complexity.ParserMachine
