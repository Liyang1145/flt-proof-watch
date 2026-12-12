import Count
import CardinalStrength
import Vanishing

set_option warningAsError true

namespace KumarVolk

open scoped BigOperators

/-- For k+2 variables, deleting one prefix coordinate bounds the exceptional
fiber count, improving the lower bound to (k+1)^(k+1). -/
theorem solution_card_strong_lower (k : ℕ) :
    (k + 1) ^ (k + 1) ≤ Fintype.card (DerivativeSolution k) := by
  rw [Fintype.card_congr (solutionEquiv k)]
  refine card_sigma_strong Last (card_root k) (fun f => fiberValue f = 0) card_last
    (fun z : Root k => z.val) Subtype.val_injective (-1 : ℂ) ?_
  intro f hf
  exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp hf)

/-- Counts distinct solutions together with the missing multiplicities. -/
theorem solution_card_deficit (k : ℕ) :
    Fintype.card (DerivativeSolution k) +
      (k + 1) * (Finset.univ.filter fun f : Prefix k => fiberValue f = 0).card =
      (k + 2) * (k + 1) ^ k := by
  rw [Fintype.card_congr (solutionEquiv k)]
  exact card_sigma_deficit Last (card_root k) (fun f => fiberValue f = 0) card_last

/-- Permuting the nontrivial roots gives at least k! singleton fibers. -/
theorem solution_card_strong_upper {k : ℕ} (hk : 0 < k) :
    Fintype.card (DerivativeSolution k) + (k + 1) * k.factorial ≤
      (k + 2) * (k + 1) ^ k := by
  rw [← solution_card_deficit k]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (factorial_le_zero_fibers hk)) _

end KumarVolk
