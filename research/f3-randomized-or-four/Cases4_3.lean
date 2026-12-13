import Core4

set_option autoImplicit false
open scoped BigOperators
namespace RandomOR4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_31 : ∀ b : Half, (31 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 31 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_60 : ∀ b : Half, (60 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 60 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_61 : ∀ b : Half, (61 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 61 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_63 : ∀ b : Half, (63 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 63 b := by
  decide +kernel

end RandomOR4
