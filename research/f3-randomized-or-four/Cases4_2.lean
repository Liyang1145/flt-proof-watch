import Core4

set_option autoImplicit false
open scoped BigOperators
namespace RandomOR4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_24 : ∀ b : Half, (24 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 24 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_25 : ∀ b : Half, (25 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 25 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_27 : ∀ b : Half, (27 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 27 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_30 : ∀ b : Half, (30 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 30 b := by
  decide +kernel

end RandomOR4
