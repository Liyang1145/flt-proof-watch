import GreedyOR

/-! Literal and oriented edge evaluation over an arbitrary field. -/

namespace GrayEdge

open RankLinear

variable {K : Type*} [Field K]

variable {m : ℕ}

/-- Evaluate the table at a Boolean vertex. -/
def point (u : Fin m → Bool) : Fin m → K :=
  fun i => if u i then 1 else 0

/-- From vertex `u`, give weight w to the neighbor along axis `t`. -/
def edge (w : K) (u : Fin m → Bool) (t : Fin m) : Fin m → K :=
  fun i => if i = t then (if u t then 1-w else w) else point u i

private theorem weight_zero_of_mismatch {u w : Fin m → Bool} {i : Fin m}
    {z : Fin m → K} (hz : z i = point u i) (hw : w i ≠ u i) :
    weight z w = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hz, point]
  revert hw
  cases w i <;> cases u i <;> simp

theorem eval_point (u : Fin m → Bool) (c : Table (K) m) :
    eval (point u) c = c u := by
  rw [eval_apply, Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · rw [Algebra.algebraMap_self_apply, weight, Finset.prod_eq_one, mul_one]
    intro i _
    cases h : u i <;> simp [point, h]
  · intro w _ hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    exact mul_eq_zero_of_right _ (weight_zero_of_mismatch rfl hi)

variable {u v : Fin m → Bool} {t : Fin m} {w : K}

private theorem weight_on_edge (he : ∀ i, i ≠ t → u i = v i) :
    weight (edge w u t) v = (if v t then edge w u t t else 1 - edge w u t t) := by
  apply Finset.prod_eq_single_of_mem t (Finset.mem_univ t)
  intro i _ hi
  simp only [edge, hi, ite_false, point, he i hi]
  cases v i <;> simp

/-- An oriented edge evaluates the ordered linear form with coefficients 1-w and w. -/
theorem eval_edge (hd : u t ≠ v t) (he : ∀ i, i ≠ t → u i = v i)
    (c : Table (K) m) :
    eval (edge w u t) c = (1-w) * c u + w * c v := by
  have huv : u ≠ v := fun h => hd (congrFun h t)
  have hu : weight (edge w u t) u = 1-w := by
    rw [weight_on_edge (fun _ _ => rfl)]
    simp only [edge, ↓reduceIte]
    cases u t <;> simp
  have hv : weight (edge w u t) v = w := by
    rw [weight_on_edge he]
    simp only [edge, ↓reduceIte]
    revert hd
    cases u t <;> cases v t <;> simp
  rw [eval_apply, ← Finset.sum_subset (Finset.subset_univ {u, v}),
    Finset.sum_pair huv, hu, hv, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply, mul_comm _ (1-w), mul_comm _ w]
  intro z _ hw
  have hdiff : ∃ i, i ≠ t ∧ z i ≠ u i := by
    by_contra! ha
    apply hw
    have two : ∀ a b d : Bool, a ≠ b → d = a ∨ d = b := by decide
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases two _ _ (z t) hd with h | h
    · left
      exact funext fun i => if hi : i = t then hi.symm ▸ h else ha i hi
    · right
      exact funext fun i => if hi : i = t then hi.symm ▸ h else (ha i hi).trans (he i hi)
  obtain ⟨i, hi, hwi⟩ := hdiff
  exact mul_eq_zero_of_right _ (weight_zero_of_mismatch (by simp [edge, hi]) hwi)

/-- A multiplier distinct from one gives an oriented edge query imposing the relation. -/
theorem eval_edge_eq_zero_iff (rho : K) (hne : rho ≠ 1)
    (hd : u t ≠ v t) (he : ∀ i, i ≠ t → u i = v i)
    (c : Table K m) :
    eval (edge (1-rho)⁻¹ u t) c = 0 ↔ c v = rho * c u := by
  let w : K := (1-rho)⁻¹
  have hz : (1-rho : K) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hn : w ≠ 0 := inv_ne_zero hz
  have hmul : (1-rho)*w=1 := mul_inv_cancel₀ hz
  have hw : 1-w=w*(-rho) := by
    calc
      1-w = (1-rho)*w-w := by rw [hmul]
      _ = w*(-rho) := by ring
  change eval (edge w u t) c = 0 ↔ _
  rw [eval_edge hd he, hw, mul_assoc, ← mul_add, mul_eq_zero, neg_mul, neg_add_eq_zero]
  simp [hn, eq_comm]

end GrayEdge
