import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Complex.Basic

set_option warningAsError true

/-!
# The gradient of a complex power sum

The derivative calculation in Kumar–Volk, arXiv:2609.34462, Claim 3.1.
The variable type is arbitrary and finite, so the result applies directly
to either a tuple of length `k + 2` or a split indexing type.
-/

noncomputable section

namespace KumarVolk

open MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- The sum of the `n`th powers of the coordinate variables. -/
def powerSum (n : ℕ) : MvPolynomial ι ℂ := ∑ i : ι, X i ^ n

theorem eval_powerSum (n : ℕ) (x : ι → ℂ) :
    eval x (powerSum n) = ∑ i : ι, x i ^ n := by
  simp [powerSum]

/-- Only the diagonal summand contributes to the formal partial derivative. -/
theorem pderiv_powerSum (n : ℕ) (i : ι) :
    pderiv i (powerSum n) = (n : MvPolynomial ι ℂ) * X i ^ (n - 1) := by
  rw [powerSum, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [pderiv_pow, pderiv_X_self, mul_one]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]

theorem eval_pderiv_powerSum (n : ℕ) (x : ι → ℂ) (i : ι) :
    eval x (pderiv i (powerSum n)) = (n : ℂ) * x i ^ (n - 1) := by
  rw [pderiv_powerSum, map_mul, map_natCast, map_pow, eval_X]

/-- At the normalized coordinate, the partial derivative is nonzero. -/
theorem eval_pderiv_anchor_ne_zero (k : ℕ) (x : ι → ℂ) (a : ι) (ha : x a = 1) :
    eval x (pderiv a (powerSum (k + 2))) ≠ 0 := by
  rw [eval_pderiv_powerSum, ha, one_pow, mul_one]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

/-- Normalizing one coordinate turns an equality of partial derivatives into
an exact root-of-unity equation for the compared coordinate. -/
theorem eval_pderiv_eq_anchor_iff (k : ℕ) (x : ι → ℂ) (i a : ι) (ha : x a = 1) :
    eval x (pderiv i (powerSum (k + 2))) = eval x (pderiv a (powerSum (k + 2))) ↔
      x i ^ (k + 1) = 1 := by
  rw [eval_pderiv_powerSum, eval_pderiv_powerSum, ha, one_pow]
  exact mul_right_inj' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end KumarVolk
