import Core4

set_option autoImplicit false
open scoped BigOperators
namespace RandomOR4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_0 : ∀ b : Half, (0 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 0 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_1 : ∀ b : Half, (1 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 1 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_3 : ∀ b : Half, (3 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 3 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_6 : ∀ b : Half, (6 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 6 b := by
  decide +kernel

end RandomOR4
