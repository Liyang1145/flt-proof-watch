import Budget3Data
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
namespace SmallBatch.Budget3
open RandomOR3 (Query)
theorem head15 : ∀ b c : Query, (15 : Query) ≤ b → b ≤ c → total [15,b,c] ≤ 572 := by decide +kernel
theorem head16 : ∀ b c : Query, (16 : Query) ≤ b → b ≤ c → total [16,b,c] ≤ 572 := by decide +kernel
theorem head17 : ∀ b c : Query, (17 : Query) ≤ b → b ≤ c → total [17,b,c] ≤ 572 := by decide +kernel
theorem head18 : ∀ b c : Query, (18 : Query) ≤ b → b ≤ c → total [18,b,c] ≤ 572 := by decide +kernel
theorem head19 : ∀ b c : Query, (19 : Query) ≤ b → b ≤ c → total [19,b,c] ≤ 572 := by decide +kernel
end SmallBatch.Budget3
