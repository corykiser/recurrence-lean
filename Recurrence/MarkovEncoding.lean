import Recurrence.MarkovEmbeddingSize
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prefix-free encoding of the transition matrix and rewards

Write sixteen rationals in row-major order followed by four rewards.
The fixed dimensions and the self-delimiting rational codes allow
another binary word to follow without a separator.
-/
namespace Recurrence.MatrixDynamics.Markov
open Complexity CosineBarrier

private def block {α : Type} (c : α → List Bool) {n : ℕ} (x : Fin n → α) :=
  (List.ofFn x).flatMap c

private theorem block_succ {α : Type} (c : α → List Bool) {n : ℕ} (x : Fin (n+1) → α) :
    block c x = c (x 0) ++ block c (fun i : Fin n => x i.succ) := by
  rw [block, List.ofFn_succ, List.flatMap_cons]
  rfl

private theorem block_length {α : Type} (c : α → List Bool) {n : ℕ} (x : Fin n → α) :
    (block c x).length = ∑ i, (c (x i)).length := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block_succ, List.length_append, Fin.sum_univ_succ, ih]

private theorem block_cancel {α : Type} {c : α → List Bool}
    (hc : ∀ {a b s t}, c a ++ s = c b ++ t → a = b ∧ s = t)
    {n : ℕ} {x y : Fin n → α} {s t : List Bool}
    (h : block c x ++ s = block c y ++ t) : x = y ∧ s = t := by
  induction n generalizing s t with
  | zero =>
    simp only [block,List.ofFn_zero,List.flatMap_nil,List.nil_append] at h
    exact ⟨Subsingleton.elim _ _,h⟩
  | succ n ih =>
    rw [block_succ,block_succ c y,List.append_assoc,List.append_assoc] at h
    obtain ⟨h₀,h'⟩ := hc h
    obtain ⟨hs,ht⟩ := ih h'
    refine ⟨?_,ht⟩
    funext i
    exact Fin.cases h₀ (fun j => congrFun hs j) i

def dataCode (A : Mat 4 4) (v : Vec 4) : List Bool :=
  block (block Input.ratCode (n := 4)) (fun i => A i) ++ block Input.ratCode v

theorem dataCode_length (A : Mat 4 4) (v : Vec 4) :
    (dataCode A v).length = dataBits A v := by
  simp only [dataCode, List.length_append, block_length, Input.ratCode_length, dataBits]

/-- Decoding a complete instance leaves the following bits unambiguous. -/
theorem dataCode_cancel {A B : Mat 4 4} {v w : Vec 4} {s t : List Bool}
    (h : dataCode A v ++ s = dataCode B w ++ t) : A = B ∧ v = w ∧ s = t := by
  rw [dataCode,dataCode,List.append_assoc,List.append_assoc] at h
  obtain ⟨hA,h'⟩ := block_cancel (block_cancel Input.ratCode_cancel) h
  obtain ⟨hv,hs⟩ := block_cancel Input.ratCode_cancel h'
  refine ⟨?_,hv,hs⟩
  exact Matrix.ext fun i j => congrFun (congrFun hA i) j

theorem dataCode_injective {A B : Mat 4 4} {v w : Vec 4}
    (h : dataCode A v = dataCode B w) : A = B ∧ v = w := by
  obtain ⟨hA,hv,_⟩ := dataCode_cancel (s := []) (t := []) (congrArg (· ++ []) h)
  exact ⟨hA,hv⟩

theorem embedding_code_size (a : ℚ) (q : ℕ) :
    (dataCode (transition a) (reward a q)).length ≤ 163840 * paramBits a q :=
  (dataCode_length _ _).le.trans (embedding_size a q)

end Recurrence.MatrixDynamics.Markov
