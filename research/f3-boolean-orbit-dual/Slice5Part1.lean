import OrbitProfiles
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
open scoped BigOperators
namespace OrbitAction
theorem slice_cap_5_1 : (∑ q ∈ slice 5 1, profile mask5 ticket5 q) ≤ 2256 * (slice 5 1).card := by decide +kernel
theorem slice_cap_5_4 : (∑ q ∈ slice 5 4, profile mask5 ticket5 q) ≤ 2256 * (slice 5 4).card := by decide +kernel
end OrbitAction
