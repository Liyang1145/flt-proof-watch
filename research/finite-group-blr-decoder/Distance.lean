import BLRBase
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Counting the distance to a majority decoder for the three-query additive test. -/

namespace BLR

open Finset

variable {G : Type*} [AddGroup G] [Fintype G]

private theorem count_reject_rows (f : G → ZMod 2) :
    (badPairs f).card = ∑ x, (badVotes f x (f x)).card := by
  unfold badPairs badVotes
  rw [card_filter, Fintype.sum_prod_type]
  simp only [card_filter, vote, ne_eq, sub_eq_iff_eq_add]

/-- At every disagreement, more than two thirds of the second inputs witness rejection. -/
theorem distance_bound (f g : G → ZMod 2)
    (h : ∀ x, 3 * (badVotes f x (g x)).card < Fintype.card G) :
    2 * distance f g * Fintype.card G ≤ 3 * (badPairs f).card := by
  classical
  rw [count_reject_rows, distance, card_filter, mul_sum, sum_mul, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : f x = g x
  · simp [hx]
  have hcover : univ ⊆ badVotes f x (f x) ∪ badVotes f x (g x) := by
    intro y _
    rw [mem_union, mem_badVotes, mem_badVotes]
    exact or_iff_not_imp_left.mpr fun hy => (not_not.mp hy).symm ▸ hx
  have hc := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_univ] at hc
  rw [ite_eq_left hx, mul_one]
  specialize h x
  omega

private theorem pointwise_rejection_bound (a b c u v : ZMod 2) :
    let i : ℕ := if a ≠ u then 1 else 0
    let j : ℕ := if b ≠ v then 1 else 0
    let k : ℕ := if c ≠ u + v then 1 else 0
    i + j + k ≤ (if c ≠ a + b then 1 else 0) + 2 * (i * j + i * k + j * k) := by
  by_cases ha : a = u <;> by_cases hb : b = v <;> by_cases hc : c = u + v <;>
    by_cases hd : c = a + b <;> simp_all

/-- Each of the three pairs among x, y and x+y is uniform, even for a
noncommutative input group. Counting pairs of errors corrects for double counting. -/
theorem additive_distance_quadratic (f g : G → ZMod 2)
    (hg : ∀ x y, g (x + y) = g x + g y) :
    3 * distance f g * Fintype.card G ≤ (badPairs f).card + 6 * distance f g ^ 2 := by
  let e : G → ℕ := fun x => if f x ≠ g x then 1 else 0
  let r : G → G → ℕ := fun x y => if f (x + y) ≠ f x + f y then 1 else 0
  have he : ∑ x, e x = distance f g := by rw [distance, card_filter]
  have hr : ∑ x, ∑ y, r x y = (badPairs f).card := by
    rw [badPairs, card_filter, Fintype.sum_prod_type]
  have hl (x : G) : ∑ y, e (x + y) = distance f g :=
    (Equiv.sum_comp (Equiv.addLeft x) e).trans he
  have ht (y : G) : ∑ x, e (x + y) = distance f g :=
    (Equiv.sum_comp (Equiv.addRight y) e).trans he
  have hyz : ∑ x, ∑ y, e y * e (x + y) = distance f g * distance f g := by
    rw [sum_comm]
    simp only [← mul_sum, ht, ← sum_mul, he]
  have h : ∑ x, ∑ y, (e x + e y + e (x + y)) ≤
      ∑ x, ∑ y, (r x y + 2 * (e x * e y + e x * e (x + y) + e y * e (x + y))) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold e r
    rw [hg]
    exact pointwise_rejection_bound _ _ _ _ _
  simp only [sum_add_distrib, ← mul_sum, hyz, hr, hl, he, sum_const, card_univ,
    smul_eq_mul, ← sum_mul] at h
  ring_nf at h ⊢
  exact h

/-- Below relative distance one third, rejection dominates the relative distance. -/
theorem additive_distance_bound (f g : G → ZMod 2)
    (hg : ∀ x y, g (x + y) = g x + g y) (hd : 3 * distance f g ≤ Fintype.card G) :
    distance f g * Fintype.card G ≤ (badPairs f).card := by
  have h := additive_distance_quadratic f g hg
  have h' := Nat.mul_le_mul_left (distance f g) hd
  rw [Nat.mul_left_comm] at h'
  rw [Nat.mul_assoc, sq] at h
  omega

end BLR
