import OrbitProfiles
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
open scoped BigOperators
namespace OrbitAction
theorem slice_cap_5_2 : (∑ q ∈ slice 5 2, profile mask5 ticket5 q) ≤ 2256 * (slice 5 2).card := by decide +kernel
theorem slice_cap_5_5 : (∑ q ∈ slice 5 5, profile mask5 ticket5 q) ≤ 2256 * (slice 5 5).card := by decide +kernel
end OrbitAction
