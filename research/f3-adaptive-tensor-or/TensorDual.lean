import AdaptiveCore
import TensorGeometry
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
open scoped BigOperators

namespace TensorOR
open AdaptiveOR

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev BlockWitness := RandomOR4.Index
abbrev Witness (b : Nat) := Fin b → BlockWitness

def blockWeight (j : BlockWitness) : K := ((RandomOR4.hard j).2 : K) / 3464

theorem block_weight_nonneg (j : BlockWitness) : 0 ≤ (blockWeight j : K) :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem block_weight_sum : (∑ j : BlockWitness, (blockWeight j : K)) = 1 := by
  simp only [blockWeight, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    RandomOR4.witnesses_total]
  norm_num

theorem block_hit_cap (q : BlockQuery) :
    (∑ j : BlockWitness, (blockWeight j : K) *
      hitWeight (RandomOR4.eval (RandomOR4.hard j).1 q)) ≤ 156 / 433 := by
  have hh (x : BlockTable) : (hitWeight (RandomOR4.eval x q) : K) = (RandomOR4.hit x q : K) := by
    rw [RandomOR4.hit_as_indicator]
    by_cases h : RandomOR4.eval x q = 0 <;> simp [hitWeight, h]
  have h₀ : (∑ i : BlockWitness, ((RandomOR4.hard i).2 : K) *
      (RandomOR4.hit (RandomOR4.hard i).1 q : K)) ≤ 1248 := by
    rcases q with ⟨a,b⟩
    exact_mod_cast RandomOR4.point_cap a b
  calc
    _ = (∑ i : BlockWitness, ((RandomOR4.hard i).2 : K) *
        (RandomOR4.hit (RandomOR4.hard i).1 q : K)) / 3464 := by
      simp only [blockWeight, hh, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ 1248 / 3464 := div_le_div_of_nonneg_right h₀ (by norm_num)
    _ = _ := by norm_num

def witnessWeight {b : Nat} (x : Witness b) : K := ∏ i, blockWeight (x i)

theorem witness_law (b : Nat) : Law (witnessWeight (K := K) (b := b)) := by
  constructor
  · intro x
    exact Finset.prod_nonneg fun i _ => block_weight_nonneg (x i)
  · unfold witnessWeight
    rw [← Fintype.prod_sum]
    simp [block_weight_sum]

def witnessTable {b : Nat} (x : Witness b) : Table b :=
  tensor fun i => (RandomOR4.hard (x i)).1

theorem witness_positive {b : Nat} (x : Witness b) : witnessTable x ≠ (fun _ => false) :=
  tensor_ne_zero _ fun i => RandomOR4.witnesses_nonzero (x i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem hit_prod {b : Nat} (v : Fin b → F) :
    (hitWeight (∏ i, v i) : K) = ∏ i, hitWeight (v i) := by
  by_cases h : ∀ i, v i ≠ 0
  · have hp : (∏ i, v i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h i
    simp [hitWeight, hp, h]
  · obtain ⟨i, hni⟩ := not_forall.mp h
    have hi : v i = 0 := not_ne_iff.mp hni
    have hzero : (∏ j, v j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hprod : (∏ j, (hitWeight (v j) : K)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hitWeight, hi])
    rw [hprod, hzero]
    simp [hitWeight]

private theorem product_mono {I : Type*} [Fintype I] (f g : I → K)
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    (∏ i, f i) ≤ ∏ i, g i := by
  classical
  have h (s : Finset I) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact mul_le_mul (hfg i) ih (Finset.prod_nonneg fun j _ => hf j) ((hf i).trans (hfg i))
  exact h Finset.univ

set_option maxHeartbeats 3000000 in
theorem tensor_hit_cap {b : Nat} (q : Query b) :
    (∑ x : Witness b, (witnessWeight x : K) *
      hitWeight (interpolate (witnessTable x) q)) ≤ (156 / 433) ^ b := by
  calc
    _ = ∑ x : Witness b, ∏ i, (blockWeight (x i) : K) *
        hitWeight (RandomOR4.eval (RandomOR4.hard (x i)).1 (q i)) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [witnessWeight, witnessTable, interpolation_tensor, hit_prod, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ j : BlockWitness, (blockWeight j : K) *
        hitWeight (RandomOR4.eval (RandomOR4.hard j).1 (q i)) := (Fintype.prod_sum fun (i : Fin b) (j : BlockWitness) =>
          (blockWeight j : K) * hitWeight (RandomOR4.eval (RandomOR4.hard j).1 (q i))).symm
    _ ≤ ∏ _i : Fin b, (156 / 433 : K) :=
      product_mono _ _
        (fun i => Finset.sum_nonneg fun j _ => mul_nonneg (block_weight_nonneg j)
          (hit_nonneg (RandomOR4.eval (RandomOR4.hard j).1 (q i))))
        (fun i => block_hit_cap (q i))
    _ = (156 / 433) ^ b := by simp [div_pow]

end TensorOR
