import Core4

set_option autoImplicit false
open scoped BigOperators
namespace RandomOR4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_7 : ∀ b : Half, (7 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 7 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_15 : ∀ b : Half, (15 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 15 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_22 : ∀ b : Half, (22 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 22 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_23 : ∀ b : Half, (23 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 23 b := by
  decide +kernel

end RandomOR4
