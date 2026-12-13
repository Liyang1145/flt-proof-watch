import Budget3Data
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
namespace SmallBatch.Budget3
open RandomOR3 (Query)
theorem head5 : ∀ b c : Query, (5 : Query) ≤ b → b ≤ c → total [5,b,c] ≤ 572 := by decide +kernel
theorem head6 : ∀ b c : Query, (6 : Query) ≤ b → b ≤ c → total [6,b,c] ≤ 572 := by decide +kernel
theorem head7 : ∀ b c : Query, (7 : Query) ≤ b → b ≤ c → total [7,b,c] ≤ 572 := by decide +kernel
theorem head8 : ∀ b c : Query, (8 : Query) ≤ b → b ≤ c → total [8,b,c] ≤ 572 := by decide +kernel
theorem head9 : ∀ b c : Query, (9 : Query) ≤ b → b ≤ c → total [9,b,c] ≤ 572 := by decide +kernel
end SmallBatch.Budget3
