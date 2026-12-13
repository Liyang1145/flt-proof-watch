import Core4

set_option autoImplicit false
open scoped BigOperators
namespace RandomOR4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_127 : ∀ b : Half, (127 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 127 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_255 : ∀ b : Half, (255 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 255 b := by
  decide +kernel

end RandomOR4
