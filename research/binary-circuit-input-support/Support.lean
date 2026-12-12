import PEqualNP.Defs.BinaryCircuit
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import SemanticGeneric

set_option autoImplicit false

namespace PEqualNP.MetaComplexity

/-- Bounded input indices occurring syntactically in the gate or output pointers. -/
def binaryInputSupport (C : BinaryCircuit) (R : ℕ) : Finset (Fin R) :=
  Finset.univ.filter fun i : Fin R =>
    i.val ∈ C.output :: C.gates.flatMap (fun g => [g.left, g.right])

theorem mem_binaryInputSupport (C : BinaryCircuit) (R : ℕ) (i : Fin R) :
    i ∈ binaryInputSupport C R ↔
      C.output = i.val ∨ ∃ g ∈ C.gates, g.left = i.val ∨ g.right = i.val := by
  simp [binaryInputSupport, eq_comm]

theorem binaryInputSupport_least (C : BinaryCircuit) (R : ℕ) (S : Finset (Fin R))
    (hout : ∀ i : Fin R, C.output = i.val → i ∈ S)
    (hgate : ∀ g ∈ C.gates, ∀ i : Fin R, (g.left = i.val ∨ g.right = i.val) → i ∈ S) :
    binaryInputSupport C R ⊆ S := by
  intro i hi
  rcases (mem_binaryInputSupport C R i).mp hi with h | ⟨g, hg, h⟩
  · exact hout i h
  · exact hgate g hg i h

theorem binaryInputSupport_card (C : BinaryCircuit) (R : ℕ) :
    (binaryInputSupport C R).card ≤ min R (2 * C.size + 1) := by
  apply le_min
  · simpa using (Finset.card_le_univ (binaryInputSupport C R))
  · let L := C.output :: C.gates.flatMap (fun g => [g.left, g.right])
    have hlen : L.length = 2 * C.size + 1 := by
      simp [L, BinaryCircuit.size, List.map_const', Nat.mul_comm]
    refine (Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn).trans
      (L.toFinset_card_le.trans_eq hlen)
    intro i hi
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2

theorem eval_eq_of_agree_on_binaryInputSupport (C : BinaryCircuit) (R : ℕ)
    (x y : Fin R → Bool) (h : ∀ i ∈ binaryInputSupport C R, x i = y i) :
    C.eval (List.ofFn x) = C.eval (List.ofFn y) := by
  let L := C.output :: C.gates.flatMap (fun g => [g.left, g.right])
  have hgates : ∀ g ∈ C.gates, g.left ∈ L ∧ g.right ∈ L := by
    intro g hg
    constructor
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg, by simp⟩)
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg, by simp⟩)
  have hagree : ∀ j ∈ L, (List.ofFn x).getD j false = (List.ofFn y).getD j false := by
    intro j hj
    by_cases hlt : j < R
    · rw [List.getD_eq_getElem (List.ofFn x) false (by simpa using hlt),
          List.getD_eq_getElem (List.ofFn y) false (by simpa using hlt), List.getElem_ofFn, List.getElem_ofFn]
      exact h ⟨j, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · have hge := Nat.le_of_not_gt hlt
      rw [List.getD_eq_default (List.ofFn x) false (by simpa using hge),
          List.getD_eq_default (List.ofFn y) false (by simpa using hge)]
  exact fold_preserves_pointer_agreement BinaryGate.left BinaryGate.right BinaryGate.op
    (· ∈ L) C.gates (List.ofFn x) (List.ofFn y) (by simp) hgates hagree
    C.output List.mem_cons_self

end PEqualNP.MetaComplexity

#print axioms PEqualNP.MetaComplexity.binaryInputSupport_card
#print axioms PEqualNP.MetaComplexity.binaryInputSupport_least
#print axioms PEqualNP.MetaComplexity.eval_eq_of_agree_on_binaryInputSupport
