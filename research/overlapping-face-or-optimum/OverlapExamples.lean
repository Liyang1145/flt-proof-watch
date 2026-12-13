import OverlapOptimum

namespace OverlapOR
open PairOR

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- This closes the 11-vs-12 gap left by lifting the four-variable witness. -/
theorem seven_six_optimum (q : ℕ) :
    (∃ T : Tree (ZMod 7) (Fin 6 → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 11 ≤ q := by
  simpa [OverlapBudget.cost] using
    (adaptive_iff_ceiling (p := 7) (s := 0) (b := 1) (r := 2) (n := 6) (q := q)
      (K := ZMod 7) (by simp) (by decide) (by decide))

theorem fortyNine_seven_optimum {K : Type} [Field K] [Fintype K]
    (hK : Fintype.card K = 49) (q : ℕ) :
    (∃ T : Tree K (Fin 7 → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 11 ≤ q := by
  simpa [OverlapBudget.cost] using
    (adaptive_iff_ceiling (p := 7) (s := 1) (b := 1) (r := 2) (n := 7) (q := q)
      hK (by decide) (by decide))

theorem thirteen_six_optimum (q : ℕ) :
    (∃ T : Tree (ZMod 13) (Fin 6 → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 6 ≤ q := by
  simpa [OverlapBudget.cost] using
    (adaptive_iff_ceiling (p := 13) (s := 0) (b := 2) (r := 2) (n := 6) (q := q)
      (K := ZMod 13) (by simp) (by decide) (by decide))

end OverlapOR
