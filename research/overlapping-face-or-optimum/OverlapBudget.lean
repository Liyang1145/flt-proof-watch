import FiniteRankTools

/-! Exact integer accounting for the overlapping-face construction. -/

namespace OverlapBudget

/-- Number of scalar queries at capacity `2^s * (p-1)`. -/
def cost (p s n : ℕ) : ℕ :=
  (2 ^ n + (2 ^ s * (p - 1) - 1)) / (2 ^ s * (p - 1))

variable {p b r s m n q : ℕ}

/-- A cost bound is equivalent to the corresponding linear capacity bound. -/
theorem cost_le_iff (hp : p.Prime) :
    cost p s n ≤ q ↔ 2 ^ n ≤ q * (2 ^ s * (p - 1)) :=
  PairOR.ceiling_budget_iff _ _
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.sub_pos_of_lt hp.one_lt))

/-- Removing a full layer subtracts an integer number of queries, so no
rounding loss accumulates from one layer to the next. -/
theorem cost_step (hp : p.Prime) (hgap : p - 1 = 2 ^ (b + r) - 2 ^ b) (hsm : s ≤ m) :
    cost p s (m + (b + r)) = cost p s (m + b) + 2 ^ (m - s) := by
  have h : 2 ^ b + (p - 1) = 2 ^ (b + r) := by
    rw [hgap, Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b r))]
  have hsize : 2 ^ (m + (b + r)) = 2 ^ (m + b) + 2 ^ (m - s) * (2 ^ s * (p - 1)) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hsm, Nat.pow_add 2 m b,
      ← Nat.mul_add, h, Nat.pow_add]
  unfold cost
  rw [hsize, Nat.add_right_comm, Nat.add_mul_div_right _ _
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.sub_pos_of_lt hp.one_lt))]

/-- The largest half-face fits strictly below the characteristic, including
the boundary case `p = 2`, `b = 0`, `r = 1`. -/
theorem half_lt (hgap : p - 1 = 2 ^ (b + r) - 2 ^ b) (hr : 0 < r) :
    2 ^ (b + r - 1) < p := by
  have hle : 2 ^ b ≤ 2 ^ (b + r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : 2 ^ (b + r) = 2 ^ (b + r - 1) * 2 := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hpos := Nat.two_pow_pos b
  omega

/-- Below the first full layer, the residual cube fits in one batch. -/
theorem pow_le_half (hn : n < b + r + s) : 2 ^ n ≤ 2 ^ s * 2 ^ (b + r - 1) := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every residual cube, even the zero-dimensional cube, costs exactly one query. -/
theorem cost_one (hgap : p - 1 = 2 ^ (b + r) - 2 ^ b) (hr : 0 < r)
    (hn : n < b + r + s) : cost p s n = 1 := by
  have hcap : 2 ^ n ≤ 2 ^ s * (p - 1) :=
    (pow_le_half hn).trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (half_lt hgap hr)))
  have hpos := Nat.two_pow_pos n
  have hd : 0 < 2 ^ s * (p - 1) := hpos.trans_le hcap
  apply Nat.le_antisymm
  · apply (PairOR.ceiling_budget_iff _ _ hd).mpr
    rwa [Nat.one_mul]
  · apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.one_mul]
    omega

end OverlapBudget
