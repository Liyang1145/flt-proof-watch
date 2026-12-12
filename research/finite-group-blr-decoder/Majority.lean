import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! # Binary majority from pairwise disagreement -/

namespace BLRDecoder

open Finset

variable {A : Type*} [Fintype A]

/-- A computable majority vote, with ties broken in favor of zero. -/
def majority (v : A → ZMod 2) : ZMod 2 :=
  if #{a | v a ≠ 0} ≤ #{a | v a ≠ 1} then 0 else 1

/-- Both counts being at least a third would force at least four ninths
of all ordered pairs to disagree, by multiplying the two inequalities. -/
private lemma minority_lt_third {a b : ℕ} (h : 9 * (a * b + b * a) < 4 * (a + b) ^ 2) :
    3 * a < a + b ∨ 3 * b < a + b := by
  by_contra! hle
  nlinarith only [h, hle.1, hle.2]

/-- If fewer than four ninths of ordered pairs disagree, strictly fewer
than a third of the votes disagree with the computed majority. -/
theorem majority_spec (v : A → ZMod 2)
    (h : 9 * #{p : A × A | v p.1 ≠ v p.2} < 4 * Fintype.card A ^ 2) :
    3 * #{a | v a ≠ majority v} < Fintype.card A := by
  let Z := univ.filter fun a => v a = 0
  let O := univ.filter fun a => v a ≠ 0
  have hsum : Z.card + O.card = Fintype.card A :=
    card_filter_add_card_filter_not (s := univ) (fun a => v a = 0)
  have hd : Disjoint Z O := disjoint_filter_filter_not _ _ _
  have hpair : (univ.filter fun p : A × A => v p.1 ≠ v p.2) =
      (Z ×ˢ O).disjUnion (O ×ˢ Z) (disjoint_product.mpr (Or.inl hd)) := by
    ext ⟨x, y⟩
    simp only [Z, O, mem_filter, mem_univ, true_and, mem_disjUnion, mem_product]
    exact (by decide : ∀ a b : ZMod 2, a ≠ b ↔ a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = 0) (v x) (v y)
  have hone : (univ.filter fun a => v a ≠ 1) = Z := by
    ext x
    simp only [Z, mem_filter, mem_univ, true_and]
    exact (by decide : ∀ a : ZMod 2, a ≠ 1 ↔ a = 0) (v x)
  rw [hpair, card_disjUnion, card_product, card_product, ← hsum] at h
  have hmin := minority_lt_third h
  rw [majority, hone]
  change 3 * #{a | v a ≠ if O.card ≤ Z.card then 0 else 1} < Fintype.card A
  split
  · change 3 * O.card < Fintype.card A
    omega
  · rw [hone]
    omega

/-- Existence form of the strict two-thirds majority lemma. -/
theorem exists_majority (v : A → ZMod 2)
    (h : 9 * #{p : A × A | v p.1 ≠ v p.2} < 4 * Fintype.card A ^ 2) :
    ∃ c : ZMod 2, 3 * #{a | v a ≠ c} < Fintype.card A :=
  ⟨majority v, majority_spec v h⟩

end BLRDecoder
