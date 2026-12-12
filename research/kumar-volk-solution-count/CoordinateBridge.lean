import Derivative
import Split
import Mathlib.Logic.Equiv.Fin.Basic

set_option warningAsError true

namespace KumarVolk

open MvPolynomial

/-- Definition 2.2 in the paper's order: first `k` coordinates, anchor, final variable. -/
def Solution (k : ℕ) (x : Fin (k + 2) → ℂ) : Prop :=
  eval x (powerSum (k + 2)) = 0 ∧
    x (Fin.last k).castSucc = 1 ∧
    ∀ i : Fin k, eval x (pderiv i.castSucc.castSucc (powerSum (k + 2))) =
      eval x (pderiv (Fin.last k).castSucc (powerSum (k + 2)))

/-- Label the anchor by `false` and the final variable by `true`. -/
def coordinateEquiv (k : ℕ) : Idx k ≃ Fin (k + 2) :=
  (Equiv.sumCongr (Equiv.refl (Fin k)) finTwoEquiv.symm).trans finSumFinEquiv

theorem solution_iff_normalized (k : ℕ) (x : Fin (k + 2) → ℂ) :
    Solution k x ↔ Normalized k (x ∘ coordinateEquiv k) := by
  unfold Solution Normalized
  rw [eval_powerSum, ← (coordinateEquiv k).sum_comp (fun i => x i ^ (k + 2))]
  refine and_congr_right fun _ => and_congr_right fun ha => forall_congr' fun i => ?_
  exact eval_pderiv_eq_anchor_iff k x i.castSucc.castSucc (Fin.last k).castSucc ha

/-- The original derivative system is equivalent to a choice of roots of unity
and a single compatible last coordinate. -/
def solutionEquiv (k : ℕ) :
    {x : Fin (k + 2) → ℂ // Solution k x} ≃ ((u : Prefix k) × Last u) :=
  (Equiv.subtypeEquiv ((coordinateEquiv k).symm.arrowCongr (Equiv.refl ℂ))
    (solution_iff_normalized k)).trans (normalizedEquiv k)

end KumarVolk
