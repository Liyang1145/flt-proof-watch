import OrbitProfiles
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
open scoped BigOperators
namespace OrbitAction
theorem slice_cap_5_0 : (∑ q ∈ slice 5 0, profile mask5 ticket5 q) ≤ 2256 * (slice 5 0).card := by decide +kernel
theorem slice_cap_5_3 : (∑ q ∈ slice 5 3, profile mask5 ticket5 q) ≤ 2256 * (slice 5 3).card := by decide +kernel
end OrbitAction
