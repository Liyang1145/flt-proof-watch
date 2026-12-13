import Budget3Data
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
namespace SmallBatch.Budget3
open RandomOR3 (Query)
theorem head10 : ∀ b c : Query, (10 : Query) ≤ b → b ≤ c → total [10,b,c] ≤ 572 := by decide +kernel
theorem head11 : ∀ b c : Query, (11 : Query) ≤ b → b ≤ c → total [11,b,c] ≤ 572 := by decide +kernel
theorem head12 : ∀ b c : Query, (12 : Query) ≤ b → b ≤ c → total [12,b,c] ≤ 572 := by decide +kernel
theorem head13 : ∀ b c : Query, (13 : Query) ≤ b → b ≤ c → total [13,b,c] ≤ 572 := by decide +kernel
theorem head14 : ∀ b c : Query, (14 : Query) ≤ b → b ≤ c → total [14,b,c] ≤ 572 := by decide +kernel
end SmallBatch.Budget3
