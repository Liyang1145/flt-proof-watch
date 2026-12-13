import Budget3Data
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
namespace SmallBatch.Budget3
open RandomOR3 (Query)
theorem head20 : ∀ b c : Query, (20 : Query) ≤ b → b ≤ c → total [20,b,c] ≤ 572 := by decide +kernel
theorem head21 : ∀ b c : Query, (21 : Query) ≤ b → b ≤ c → total [21,b,c] ≤ 572 := by decide +kernel
theorem head22 : ∀ b c : Query, (22 : Query) ≤ b → b ≤ c → total [22,b,c] ≤ 572 := by decide +kernel
theorem head23 : ∀ b c : Query, (23 : Query) ≤ b → b ≤ c → total [23,b,c] ≤ 572 := by decide +kernel
theorem head24 : ∀ b c : Query, (24 : Query) ≤ b → b ≤ c → total [24,b,c] ≤ 572 := by decide +kernel
end SmallBatch.Budget3
