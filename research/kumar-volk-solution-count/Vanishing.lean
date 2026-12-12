import Count
import Mathlib.Data.Fintype.Perm

set_option warningAsError true

namespace KumarVolk

/-- The all-ones prefix has maximal fiber, even when `k = 0`. -/
theorem exists_full_fiber (k : ℕ) : ∃ u : Prefix k, Fintype.card (Last u) = k + 2 := by
  let u : Prefix k := fun _ => ⟨1, one_pow _⟩
  have hu : fiberValue u ≠ 0 := by
    have h : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have hs : (∑ i, (u i : ℂ)) = (k : ℂ) := by simp [u]
    rw [fiberValue, hs, sub_eq_add_neg, ← neg_add, neg_ne_zero]
    exact h
  exact ⟨u, by simp [card_last, hu]⟩

/-- For `k > 0`, permuting all nontrivial powers of a primitive `(k + 1)`-th
root gives at least `k!` distinct prefixes whose only extension has last entry zero. -/
theorem factorial_le_zero_fibers {k : ℕ} [Fintype (Root k)] (hk : 0 < k) :
    k.factorial ≤ (Finset.univ.filter (fun u : Prefix k => fiberValue u = 0)).card := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (k + 1 : ℕ))
  have hζ : IsPrimitiveRoot ζ (k + 1) := Complex.isPrimitiveRoot_exp _ k.succ_ne_zero
  let u : Prefix k := fun i => ⟨ζ ^ (i.val + 1), by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩
  have hinj : Function.Injective u := by
    intro i j e
    exact Fin.ext (Nat.succ.inj (hζ.pow_inj (Nat.succ_lt_succ i.isLt)
      (Nat.succ_lt_succ j.isLt) (congrArg Subtype.val e)))
  have hu : fiberValue u = 0 := by
    have hs := hζ.geom_sum_eq_zero (Nat.succ_lt_succ hk)
    rw [Finset.sum_range_succ', pow_zero] at hs
    unfold fiberValue
    change -(∑ i : Fin k, ζ ^ (i.val + 1)) - 1 = 0
    rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ (j + 1)), eq_neg_of_add_eq_zero_left hs,
      neg_neg, sub_self]
  let p : Equiv.Perm (Fin k) → {w : Prefix k // fiberValue w = 0} :=
    fun e => ⟨u ∘ e, by
      unfold fiberValue
      rw [show (∑ i, ((u ∘ e) i : ℂ)) = ∑ i, (u i : ℂ) from
        Equiv.sum_comp e (fun i => (u i : ℂ))]
      exact hu⟩
  have hp : Function.Injective p := fun _ _ he =>
    Equiv.ext fun i => hinj (congrFun (congrArg Subtype.val he) i)
  simpa only [Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype] using
    Fintype.card_le_of_injective p hp

#print axioms exists_full_fiber
#print axioms factorial_le_zero_fibers
end KumarVolk
