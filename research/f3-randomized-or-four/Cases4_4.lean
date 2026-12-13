import Core4

set_option autoImplicit false
open scoped BigOperators
namespace RandomOR4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_105 : ∀ b : Half, (105 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 105 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_107 : ∀ b : Half, (107 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 107 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_111 : ∀ b : Half, (111 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 111 b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_126 : ∀ b : Half, (126 : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore 126 b := by
  decide +kernel

end RandomOR4
