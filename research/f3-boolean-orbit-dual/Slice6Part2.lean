import OrbitProfiles
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
open scoped BigOperators
namespace OrbitAction
theorem slice_cap_6_2 : (∑ q ∈ slice 6 2, profile mask6 ticket6 q) ≤ 68976 * (slice 6 2).card := by decide +kernel
theorem slice_cap_6_5 : (∑ q ∈ slice 6 5, profile mask6 ticket6 q) ≤ 68976 * (slice 6 5).card := by decide +kernel
end OrbitAction
