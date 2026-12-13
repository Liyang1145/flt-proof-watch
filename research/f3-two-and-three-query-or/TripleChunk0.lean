import Budget3Data
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
namespace SmallBatch.Budget3
open RandomOR3 (Query)
theorem head0 : ∀ b c : Query, (0 : Query) ≤ b → b ≤ c → total [0,b,c] ≤ 572 := by decide +kernel
theorem head1 : ∀ b c : Query, (1 : Query) ≤ b → b ≤ c → total [1,b,c] ≤ 572 := by decide +kernel
theorem head2 : ∀ b c : Query, (2 : Query) ≤ b → b ≤ c → total [2,b,c] ≤ 572 := by decide +kernel
theorem head3 : ∀ b c : Query, (3 : Query) ≤ b → b ≤ c → total [3,b,c] ≤ 572 := by decide +kernel
theorem head4 : ∀ b c : Query, (4 : Query) ≤ b → b ≤ c → total [4,b,c] ≤ 572 := by decide +kernel
end SmallBatch.Budget3
