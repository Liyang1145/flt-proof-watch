import GreedyOR

/-!
# Literal and oriented edge queries over the eleven-element field

Fixing all but one coordinate at a Boolean vertex leaves just two contributing
terms. Choosing the free coordinate by the direction of the edge gives the
same ordered weights `(5, 7)` in either direction.
-/

namespace ElevenEdge

open RankLinear

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {m : ℕ}

/-- Evaluate the table at a Boolean vertex. -/
def point (u : Fin m → Bool) : Fin m → ZMod 11 :=
  fun i => if u i then 1 else 0

/-- From vertex `u`, give weight 7 to the neighbor along axis `t`. -/
def edge (u : Fin m → Bool) (t : Fin m) : Fin m → ZMod 11 :=
  fun i => if i = t then (if u t then 5 else 7) else point u i

private theorem weight_zero_of_mismatch {u w : Fin m → Bool} {i : Fin m}
    {z : Fin m → ZMod 11} (hz : z i = point u i) (hw : w i ≠ u i) :
    weight z w = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hz, point]
  revert hw
  cases w i <;> cases u i <;> simp

theorem eval_point (u : Fin m → Bool) (c : Table (ZMod 11) m) :
    eval (point u) c = c u := by
  rw [eval_apply, Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · rw [Algebra.algebraMap_self_apply, weight, Finset.prod_eq_one, mul_one]
    intro i _
    cases h : u i <;> simp [point, h]
  · intro w _ hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    exact mul_eq_zero_of_right _ (weight_zero_of_mismatch rfl hi)

variable {u v : Fin m → Bool} {t : Fin m}

private theorem weight_on_edge (he : ∀ i, i ≠ t → u i = v i) :
    weight (edge u t) v = (if v t then edge u t t else 1 - edge u t t) := by
  apply Finset.prod_eq_single_of_mem t (Finset.mem_univ t)
  intro i _ hi
  simp only [edge, hi, ite_false, point, he i hi]
  cases v i <;> simp

/-- An oriented edge evaluates the ordered linear form with coefficients 5 and 7. -/
theorem eval_edge (hd : u t ≠ v t) (he : ∀ i, i ≠ t → u i = v i)
    (c : Table (ZMod 11) m) :
    eval (edge u t) c = 5 * c u + 7 * c v := by
  have huv : u ≠ v := fun h => hd (congrFun h t)
  have hu : weight (edge u t) u = 5 := by
    rw [weight_on_edge (fun _ _ => rfl)]
    simp only [edge, ↓reduceIte]
    cases u t <;> decide
  have hv : weight (edge u t) v = 7 := by
    rw [weight_on_edge he]
    simp only [edge, ↓reduceIte]
    revert hd
    cases u t <;> cases v t <;> decide
  rw [eval_apply, ← Finset.sum_subset (Finset.subset_univ {u, v}),
    Finset.sum_pair huv, hu, hv, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply, mul_comm _ 5, mul_comm _ 7]
  intro w _ hw
  have hdiff : ∃ i, i ≠ t ∧ w i ≠ u i := by
    by_contra! ha
    apply hw
    have two : ∀ a b d : Bool, a ≠ b → d = a ∨ d = b := by decide
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases two _ _ (w t) hd with h | h
    · left
      exact funext fun i => if hi : i = t then hi.symm ▸ h else ha i hi
    · right
      exact funext fun i => if hi : i = t then hi.symm ▸ h else (ha i hi).trans (he i hi)
  obtain ⟨i, hi, hwi⟩ := hdiff
  exact mul_eq_zero_of_right _ (weight_zero_of_mismatch (by simp [edge, hi]) hwi)

/-- Each vanishing edge propagates a factor of 4 along the directed path. -/
theorem eval_edge_eq_zero_iff (hd : u t ≠ v t) (he : ∀ i, i ≠ t → u i = v i)
    (c : Table (ZMod 11) m) :
    eval (edge u t) c = 0 ↔ c v = 4 * c u := by
  have h : (5 : ZMod 11) = 7 * (-4) := by decide
  have hn : (7 : ZMod 11) ≠ 0 := by decide
  rw [eval_edge hd he, h, mul_assoc, ← mul_add, mul_eq_zero, neg_mul, neg_add_eq_zero]
  simp [hn, eq_comm]

end ElevenEdge
