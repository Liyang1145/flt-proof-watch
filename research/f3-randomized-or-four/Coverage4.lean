import Symmetry4
import Cases4_0
import Cases4_1
import Cases4_2
import Cases4_3
import Cases4_4
import Cases4_5

set_option autoImplicit false
open scoped BigOperators

namespace RandomOR4

private theorem representative_lower (a b : Half) (ha : a ∈ halfReps)
    (hnp : a ≠ 0 ∨ b ≠ 0) : 624 ≤ pairScore a b := by
  simp only [halfReps, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact score_0 _ hnp
  · exact score_1 _ hnp
  · exact score_3 _ hnp
  · exact score_6 _ hnp
  · exact score_7 _ hnp
  · exact score_15 _ hnp
  · exact score_22 _ hnp
  · exact score_23 _ hnp
  · exact score_24 _ hnp
  · exact score_25 _ hnp
  · exact score_27 _ hnp
  · exact score_30 _ hnp
  · exact score_31 _ hnp
  · exact score_60 _ hnp
  · exact score_61 _ hnp
  · exact score_63 _ hnp
  · exact score_105 _ hnp
  · exact score_107 _ hnp
  · exact score_111 _ hnp
  · exact score_126 _ hnp
  · exact score_127 _ hnp
  · exact score_255 _ hnp

theorem pair_lower (f b : Half) (hf : f ≠ 0 ∨ b ≠ 0) :
    624 ≤ pairScore f b := by
  have hnp : prep (normPath f) f ≠ 0 ∨ prep (normPath f) b ≠ 0 :=
    hf.imp (fun h hz => h ((prep_eq_zero _ _).1 hz)) (fun h hz => h ((prep_eq_zero _ _).1 hz))
  exact (representative_lower _ _ (normalized f) hnp).trans_eq (prep_score (normPath f) f b)

private theorem full_fin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide

private theorem sum_fin3 (u : Fin 3 → Nat) : ∑ x, u x = u 0 + u 1 + u 2 := by
  rw [full_fin3]
  simp [Finset.sum_insert, add_assoc]

theorem pair_is_score (f b : Half) :
    (∑ q : Query, ticket q * hit (f,b) q) = pairScore f b := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  unfold pairScore
  apply Finset.sum_congr rfl
  intro q _
  rw [sum_fin3]
  simp [ticket, hit, add_assoc]

theorem ticket_lower (f : Table) (hf : f ≠ (0,0)) :
    624 ≤ ∑ q : Query, ticket q * hit f q := by
  rcases f with ⟨f,b⟩
  have hn : f ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hf (Prod.ext h.1 h.2)
  rw [pair_is_score]
  exact pair_lower f b hn

end RandomOR4
