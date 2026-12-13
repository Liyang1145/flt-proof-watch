import Budget3Data
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
namespace SmallBatch.Budget3
open RandomOR3 (Query)
theorem head25 : ∀ b c : Query, (25 : Query) ≤ b → b ≤ c → total [25,b,c] ≤ 572 := by decide +kernel
theorem head26 : ∀ b c : Query, (26 : Query) ≤ b → b ≤ c → total [26,b,c] ≤ 572 := by decide +kernel
end SmallBatch.Budget3
