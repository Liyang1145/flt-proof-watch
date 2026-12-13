import TensorDual

set_option autoImplicit false
open scoped BigOperators

namespace TensorOR
open AdaptiveOR

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Acceptance probability on a Boolean truth table, with access only to its
multilinear extension over the three-element field. -/
def acceptTable {b : Nat} {S : Type*} [Fintype S] (r : S → K)
    (alg : S → Tree (Query b) F) (f : Table b) : K :=
  approval r alg (interpolate f)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem accept_zero {b : Nat} {S : Type*} [Fintype S] (r : S → K)
    (alg : S → Tree (Query b) F) :
    acceptTable r alg (fun _ => false) = approval r alg (fun _ => 0) := by
  unfold acceptTable
  congr 1
  funext q
  exact interpolate_zero q

/-- Average true-positive probability against the explicit tensorized dual. -/
theorem tensor_adaptive_average {b : Nat} {S : Type*} [Fintype S]
    (r : S → K) (hr : Law r) (alg : S → Tree (Query b) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T) :
    let e := acceptTable r alg (fun _ => false)
    (∑ x : Witness b, witnessWeight x * acceptTable r alg (witnessTable x)) ≤
      e + (1 - e) * ((T : K) * (156 / 433) ^ b) := by
  have h := adaptive_average witnessWeight (witness_law b)
    (fun (x : Witness b) => interpolate (witnessTable x)) ((156 / 433 : K)^b)
    (pow_nonneg (by norm_num) b) (fun q => tensor_hit_cap q) r hr alg T hT
  change (∑ x : Witness b, witnessWeight x * acceptTable r alg (witnessTable x)) ≤
    acceptTable r alg (fun _ => false) +
      (1 - acceptTable r alg (fun _ => false)) * ((T : K) * (156 / 433) ^ b)
  rw [accept_zero]
  exact h

/-- Even adaptive randomized algorithms with two-sided error below one half
need exponentially many queries. Only their all-zero paths are length-bounded. -/
theorem exponential_query_lower {b : Nat} {S : Type*} [Fintype S]
    (r : S → K) (hr : Law r) (alg : S → Tree (Query b) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T) (eps : K)
    (heps : 0 ≤ eps) (hhalf : eps < 1 / 2)
    (hz : acceptTable r alg (fun _ => false) ≤ eps)
    (hp : ∀ f : Table b, f ≠ (fun _ => false) → 1 - eps ≤ acceptTable r alg f) :
    ((1 - 2 * eps) / (1 - eps)) * (433 / 156) ^ b ≤ (T : K) := by
  let e := acceptTable r alg (fun _ => false)
  let p : K := (156 / 433) ^ b
  have hpos : 0 < p := pow_pos (by norm_num) _
  have he : e ≤ eps := hz
  have he₁ : 0 < 1 - e := by linarith
  have hep₁ : 0 < 1 - eps := by linarith
  have hw := witness_law (K := K) b
  have hl : 1 - eps ≤ ∑ x : Witness b, witnessWeight x * acceptTable r alg (witnessTable x) := by
    calc
      _ = (∑ x : Witness b, witnessWeight x) * (1 - eps) := by rw [hw.2, one_mul]
      _ = ∑ x : Witness b, witnessWeight x * (1 - eps) := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hp _ (witness_positive x)) (hw.1 x)
  have hA : 1 - eps ≤ e + (1 - e) * ((T : K) * p) :=
    hl.trans (tensor_adaptive_average r hr alg T hT)
  have hB : (1 - eps - e) / (1 - e) ≤ (T : K) * p := by
    apply (div_le_iff₀ he₁).2
    nlinarith only [hA]
  have hC : (1 - 2 * eps) / (1 - eps) ≤ (1 - eps - e) / (1 - e) := by
    apply (div_le_div_iff₀ hep₁ he₁).2
    have hh := mul_nonneg heps (sub_nonneg.mpr he)
    nlinarith only [hh]
  have hD := (div_le_iff₀ hpos).2 (hC.trans hB)
  have hinv : p⁻¹ = (433 / 156) ^ b := by
    unfold p
    rw [← inv_pow]
    norm_num
  rw [← hinv, ← div_eq_mul_inv]
  exact hD

theorem query_lower_one_third {b : Nat} {S : Type*} [Fintype S]
    (r : S → K) (hr : Law r) (alg : S → Tree (Query b) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T)
    (hz : acceptTable r alg (fun _ => false) ≤ 1 / 3)
    (hp : ∀ f : Table b, f ≠ (fun _ => false) → 2 / 3 ≤ acceptTable r alg f) :
    (1 / 2 : K) * (433 / 156) ^ b ≤ (T : K) := by
  have he (f : Table b) (hf : f ≠ (fun _ => false)) :
      1 - (1 / 3 : K) ≤ acceptTable r alg f := by
    convert hp f hf using 1
    norm_num
  have hh := exponential_query_lower r hr alg T hT (1 / 3) (by norm_num) (by norm_num) hz he
  convert hh using 1
  norm_num

/-- Concrete integer consequence for 32 Boolean coordinates, with 1/3 error. -/
theorem lower_at_32 {S : Type*} [Fintype S] (r : S → ℚ) (hr : Law r)
    (alg : S → Tree (Query 8) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T)
    (hz : acceptTable r alg (fun _ => false) ≤ 1 / 3)
    (hp : ∀ f : Table 8, f ≠ (fun _ => false) → 2 / 3 ≤ acceptTable r alg f) :
    1762 ≤ T := by
  have hb := query_lower_one_third r hr alg T hT hz hp
  by_contra! ht
  have hle : T ≤ 1761 := by omega
  have hle' : (T : ℚ) ≤ 1761 := by exact_mod_cast hle
  have hx : (1761 : ℚ) < (1 / 2) * (433 / 156) ^ 8 := by norm_num
  exact (not_le_of_gt hx) (hb.trans hle')

end TensorOR

#print axioms AdaptiveOR.adaptive_average
#print axioms TensorOR.interpolation_on_cube
#print axioms TensorOR.interpolation_tensor
#print axioms TensorOR.query_encoding_bijective
#print axioms TensorOR.witness_positive
#print axioms TensorOR.tensor_hit_cap
#print axioms TensorOR.exponential_query_lower
#print axioms TensorOR.query_lower_one_third
#print axioms TensorOR.lower_at_32
