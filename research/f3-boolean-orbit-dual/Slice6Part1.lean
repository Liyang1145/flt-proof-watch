import OrbitProfiles
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
open scoped BigOperators
namespace OrbitAction
theorem slice_cap_6_1 : (∑ q ∈ slice 6 1, profile mask6 ticket6 q) ≤ 68976 * (slice 6 1).card := by decide +kernel
theorem slice_cap_6_4 : (∑ q ∈ slice 6 4, profile mask6 ticket6 q) ≤ 68976 * (slice 6 4).card := by decide +kernel
end OrbitAction
