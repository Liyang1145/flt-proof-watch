import OrbitProfiles
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
open scoped BigOperators
namespace OrbitAction
theorem slice_cap_6_0 : (∑ q ∈ slice 6 0, profile mask6 ticket6 q) ≤ 68976 * (slice 6 0).card := by decide +kernel
theorem slice_cap_6_3 : (∑ q ∈ slice 6 3, profile mask6 ticket6 q) ≤ 68976 * (slice 6 3).card := by decide +kernel
theorem slice_cap_6_6 : (∑ q ∈ slice 6 6, profile mask6 ticket6 q) ≤ 68976 * (slice 6 6).card := by decide +kernel
end OrbitAction
