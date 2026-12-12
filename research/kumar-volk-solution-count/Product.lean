import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option warningAsError true

/-! Counting the last-coordinate fibers over a product of root sets. -/

namespace KumarVolk

variable {R : Type*} [Fintype R] {k m n : ℕ}
  (W : (Fin k → R) → Type*) [∀ f, Fintype (W f)]

/-- Each choice of the first `k` coordinates has between one and `n` extensions. -/
theorem card_sigma_bounds (hR : Fintype.card R = m) (hW : ∀ f, Nonempty (W f))
    (hmax : ∀ f, Fintype.card (W f) ≤ n) :
    m ^ k ≤ Fintype.card (Sigma W) ∧ Fintype.card (Sigma W) ≤ n * m ^ k := by
  have hbase : Fintype.card (Fin k → R) = m ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, hR]
  constructor
  · rw [← hbase]
    apply Fintype.card_le_of_surjective Sigma.fst
    intro f
    obtain ⟨w⟩ := hW f
    exact ⟨⟨f, w⟩, rfl⟩
  · rw [Fintype.card_sigma]
    simpa only [Finset.card_univ, hbase, Nat.nsmul_eq_mul, Nat.mul_comm] using
      Finset.sum_le_card_nsmul Finset.univ (fun f => Fintype.card (W f)) n (fun f _ => hmax f)

/-- When exactly the zero right-hand sides give singleton fibers, count those
separately to avoid overcounting the repeated root of `X ^ n = 0`. -/
theorem card_sigma_exact {K : Type*} [Zero K] [DecidableEq K] (c : (Fin k → R) → K)
    (hR : Fintype.card R = m) (hzero : ∀ f, c f = 0 → Fintype.card (W f) = 1)
    (hne : ∀ f, c f ≠ 0 → Fintype.card (W f) = n) :
    Fintype.card (Sigma W) = (Finset.univ.filter fun f => c f = 0).card +
      n * (m ^ k - (Finset.univ.filter fun f => c f = 0).card) := by
  let Z := Finset.univ.filter (fun f => c f = 0)
  let N := Finset.univ.filter (fun f => c f ≠ 0)
  have hpartition : Z.card + N.card = m ^ k := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hR] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun f => c f = 0)
  have hsum : Fintype.card (Sigma W) = (∑ _f ∈ Z, 1) + ∑ _f ∈ N, n := by
    rw [Fintype.card_sigma, ← Finset.sum_filter_add_sum_filter_not _ (fun f => c f = 0)]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun f hf => hzero f (Finset.mem_filter.mp hf).2)
      (Finset.sum_congr rfl fun f hf => hne f (Finset.mem_filter.mp hf).2)
  change Fintype.card (Sigma W) = Z.card + n * (m ^ k - Z.card)
  rw [hsum, ← hpartition, Nat.add_sub_cancel_left, Finset.sum_const, Finset.sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, Nat.mul_one, Nat.mul_comm N.card]

end KumarVolk
