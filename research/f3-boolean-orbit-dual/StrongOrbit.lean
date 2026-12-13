import OrbitTensor
import Slice5Part0
import Slice5Part1
import Slice5Part2
import Slice6Part0
import Slice6Part1
import Slice6Part2

set_option autoImplicit false
open scoped BigOperators
namespace OrbitAction
open AdaptiveOR

theorem slice5_certificate (d : Nat) (hd : d ≤ 5) :
    (∑ q ∈ slice 5 d, profile mask5 ticket5 q) ≤ 2256 * (slice 5 d).card := by
  have hh : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_cap_5_0
  · exact slice_cap_5_1
  · exact slice_cap_5_2
  · exact slice_cap_5_3
  · exact slice_cap_5_4
  · exact slice_cap_5_5

theorem slice6_certificate (d : Nat) (hd : d ≤ 6) :
    (∑ q ∈ slice 6 d, profile mask6 ticket6 q) ≤ 68976 * (slice 6 d).card := by
  have hh : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_cap_6_0
  · exact slice_cap_6_1
  · exact slice_cap_6_2
  · exact slice_cap_6_3
  · exact slice_cap_6_4
  · exact slice_cap_6_5
  · exact slice_cap_6_6

theorem one_query_cap5 (q : Query 5) :
    (∑ w : Witness 5, weight ticket5 8431 w * hitWeight (eval (world mask5 w) q)) ≤ 2256 / 8431 :=
  hit_weight_cap mask5 ticket5 8431 2256 (by decide) slice5_certificate q

theorem one_query_cap6 (q : Query 6) :
    (∑ w : Witness 6, weight ticket6 347623 w * hitWeight (eval (world mask6 w) q)) ≤ 68976 / 347623 :=
  hit_weight_cap mask6 ticket6 347623 68976 (by decide) slice6_certificate q

theorem improved_per_bit5 : (2256 / 8431 : ℚ)^4 < (156 / 433)^5 := by norm_num
theorem improved_per_bit6 : (68976 / 347623 : ℚ)^2 < (156 / 433)^3 := by norm_num
theorem six_beats_five : (68976 / 347623 : ℚ)^5 < (2256 / 8431)^6 := by norm_num

theorem coordinate_encoding : Function.Bijective num := by decide +kernel

theorem unrestricted_query_grid (n b : Nat) :
    Function.Bijective (fun (q : TensorQuery n b) j i => num (q j i)) := by
  let e := Equiv.ofBijective _ coordinate_encoding
  exact (Equiv.piCongrRight fun _ : Fin b => Equiv.piCongrRight fun _ : Fin n => e).bijective

theorem tensor_vertex_count (n b : Nat) : Fintype.card (TensorVertex n b) = 2^(n*b) := by
  simp [pow_mul]

theorem lower5 {b : Nat} {S : Type*} [Fintype S] (r : S → ℚ)
    (hr : Law r) (alg : S → Tree (TensorQuery 5 b) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T) (eps : ℚ) (heps : 0 ≤ eps) (hhalf : eps < 1 / 2)
    (hz : tensorAccept r alg (fun _ => false) ≤ eps)
    (hp : ∀ f : TensorTable 5 b, f ≠ (fun _ => false) → 1 - eps ≤ tensorAccept r alg f) :
    ((1 - 2 * eps) / (1 - eps)) * (8431 / 2256)^b ≤ (T : ℚ) :=
  exponential_lower mask5 ticket5 8431 2256 (by decide) (by decide) ticket5_sum mask5_nonzero
    slice5_certificate r hr alg T hT eps heps hhalf hz hp

theorem lower6 {b : Nat} {S : Type*} [Fintype S] (r : S → ℚ)
    (hr : Law r) (alg : S → Tree (TensorQuery 6 b) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T) (eps : ℚ) (heps : 0 ≤ eps) (hhalf : eps < 1 / 2)
    (hz : tensorAccept r alg (fun _ => false) ≤ eps)
    (hp : ∀ f : TensorTable 6 b, f ≠ (fun _ => false) → 1 - eps ≤ tensorAccept r alg f) :
    ((1 - 2 * eps) / (1 - eps)) * (347623 / 68976)^b ≤ (T : ℚ) :=
  exponential_lower mask6 ticket6 347623 68976 (by decide) (by decide) ticket6_sum mask6_nonzero
    slice6_certificate r hr alg T hT eps heps hhalf hz hp

theorem lower_at_36 {S : Type*} [Fintype S] (r : S → ℚ)
    (hr : Law r) (alg : S → Tree (TensorQuery 6 6) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T)
    (hz : tensorAccept r alg (fun _ => false) ≤ 1 / 3)
    (hp : ∀ f : TensorTable 6 6, f ≠ (fun _ => false) → 2 / 3 ≤ tensorAccept r alg f) :
    8193 ≤ T := by
  have hhp (f : TensorTable 6 6) (hf : f ≠ (fun _ => false)) :
      1 - (1 / 3 : ℚ) ≤ tensorAccept r alg f := by
    convert hp f hf using 1
    norm_num
  have hb := lower6 r hr alg T hT (1 / 3) (by norm_num) (by norm_num) hz hhp
  by_contra! ht
  have hle : T ≤ 8192 := by omega
  have hle' : (T : ℚ) ≤ 8192 := by exact_mod_cast hle
  have hx : (8192 : ℚ) < ((1 - 2 * (1 / 3)) / (1 - (1 / 3))) * (347623 / 68976)^6 := by norm_num
  exact (not_le_of_gt hx) (hb.trans hle')

end OrbitAction

#print axioms OrbitAction.match_dim
#print axioms OrbitAction.eval_action
#print axioms OrbitAction.exact_orbit_average
#print axioms OrbitAction.eval_as_count
#print axioms OrbitAction.slice5_certificate
#print axioms OrbitAction.slice6_certificate
#print axioms OrbitAction.one_query_cap5
#print axioms OrbitAction.one_query_cap6
#print axioms OrbitAction.tensor_factor
#print axioms OrbitAction.unrestricted_query_grid
#print axioms OrbitAction.lower5
#print axioms OrbitAction.lower6
#print axioms OrbitAction.lower_at_36
