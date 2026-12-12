import Product
import Mathlib.Algebra.BigOperators.Fin

set_option warningAsError true

namespace KumarVolk

variable {R : Type*} [Fintype R] {k m : ℕ}

/-- One prescribed sum determines the first coordinate from all the others. -/
theorem card_sum_fiber_le {K : Type*} [AddCancelCommMonoid K]
    (val : R → K) (hinj : Function.Injective val) (b : K)
    (Z : Finset (Fin (k + 1) → R)) (hz : ∀ f ∈ Z, ∑ i, val (f i) = b) :
    Z.card ≤ Fintype.card R ^ k := by
  rw [show Fintype.card R ^ k = (Finset.univ : Finset (Fin k → R)).card by simp]
  refine Finset.card_le_card_of_injOn (fun f i => f i.succ)
    (fun _ _ => Finset.mem_univ _) ?_
  intro f hf g hg e
  have he : (∑ i, val (f i)) = ∑ i, val (g i) := (hz f hf).trans (hz g hg).symm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at he
  have ht (i : Fin k) : f i.succ = g i.succ := congrFun e i
  simp only [ht] at he
  exact funext (Fin.cases (hinj (add_right_cancel he)) ht)

/-- Each zero fiber contributes one instead of `m+1`: the total deficit is exactly
`m` times the number of zero fibers. -/
theorem card_sigma_deficit (W : (Fin k → R) → Type*) [∀ f, Fintype (W f)]
    (hR : Fintype.card R = m) (P : (Fin k → R) → Prop) [DecidablePred P]
    (hw : ∀ f, Fintype.card (W f) = if P f then 1 else m + 1) :
    Fintype.card (Sigma W) + m * (Finset.univ.filter P).card = (m + 1) * m ^ k := by
  have h : (∑ f, if P f then m else 0) = m * (Finset.univ.filter P).card := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  rw [Fintype.card_sigma, ← h, ← Finset.sum_add_distrib]
  have he (f : Fin k → R) : Fintype.card (W f) + (if P f then m else 0) = m + 1 := by
    rw [hw f]
    split <;> omega
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hR,
    Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- Stronger than counting one extension per prefix: the exceptional constant-sum
prefixes occupy at most one slice of the product. -/
theorem card_sigma_strong {K : Type*} [AddCancelCommMonoid K]
    (W : (Fin k → R) → Type*) [∀ f, Fintype (W f)]
    (hR : Fintype.card R = k + 1) (P : (Fin k → R) → Prop) [DecidablePred P]
    (hw : ∀ f, Fintype.card (W f) = if P f then 1 else k + 2)
    (val : R → K) (hinj : Function.Injective val) (b : K)
    (hz : ∀ f, P f → ∑ i, val (f i) = b) :
    (k + 1) ^ (k + 1) ≤ Fintype.card (Sigma W) := by
  have hd := card_sigma_deficit W hR P hw
  have hle : (k + 1) * (Finset.univ.filter P).card ≤ (k + 1) ^ k := by
    cases k with
    | zero =>
      simpa only [Finset.card_univ, Fintype.card_fun, hR, Fintype.card_fin, Nat.zero_add, Nat.one_mul] using
        Finset.card_filter_le Finset.univ P
    | succ j =>
      have hZ := card_sum_fiber_le val hinj b (Finset.univ.filter P)
        (fun f hf => hz f (Finset.mem_filter.mp hf).2)
      rw [hR] at hZ
      rw [pow_succ' _ j]
      exact Nat.mul_le_mul_left _ hZ
  rw [Nat.succ_mul (k + 1)] at hd
  rw [pow_succ' _ k]
  omega

end KumarVolk
#print axioms KumarVolk.card_sum_fiber_le
#print axioms KumarVolk.card_sigma_deficit
#print axioms KumarVolk.card_sigma_strong
