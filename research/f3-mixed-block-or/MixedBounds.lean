import MixedDual
import StrongOrbit
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open scoped BigOperators
namespace MixedOR
open AdaptiveOR
open OrbitAction (F)

def five : ℚ := 8431 / 2256
def six : ℚ := 347623 / 68976
def blockGain (a b : Nat) : ℚ := five^a * six^b
abbrev Layout (a b pad : Nat) := ((Fin a × Fin 5) ⊕ (Fin b × Fin 6)) ⊕ Fin pad
abbrev Blocks (a b : Nat) :=
  (OrbitAction.TensorWitness 5 a × OrbitAction.TensorWitness 6 b) × Unit

def mixed (a b pad : Nat) : Hard (Layout a b pad) (Blocks a b) :=
  (Hard.mix
    (orbitBlocks OrbitAction.mask5 OrbitAction.ticket5 8431 2256 (by decide) (by decide)
      OrbitAction.ticket5_sum OrbitAction.mask5_nonzero OrbitAction.slice5_certificate)
    (orbitBlocks OrbitAction.mask6 OrbitAction.ticket6 347623 68976 (by decide) (by decide)
      OrbitAction.ticket6_sum OrbitAction.mask6_nonzero OrbitAction.slice6_certificate)).mix (padding _)

theorem mixed_cap_reciprocal (a b pad : Nat) :
    (mixed a b pad).cap⁻¹ = blockGain a b := by
  change ((((2256 / 8431 : ℚ)^a) * (68976 / 347623)^b) * 1)⁻¹ = _
  rw [mul_one, mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
  rfl

theorem lower_mixed {n : Nat} (a b : Nat) (hfit : 5*a + 6*b ≤ n)
    {S : Type*} [Fintype S] (r : S → ℚ) (hr : Law r)
    (alg : S → Tree (Query (Fin n)) F) (T : Nat) (hT : ∀ s, (zeroPath (alg s)).length ≤ T)
    (eps : ℚ) (heps : 0 ≤ eps) (hhalf : eps < 1 / 2)
    (hz : accept r alg (fun _ => false) ≤ eps)
    (hp : ∀ f : Table (Fin n), f ≠ (fun _ => false) → 1 - eps ≤ accept r alg f) :
    ((1 - 2 * eps) / (1 - eps)) * blockGain a b ≤ (T : ℚ) := by
  let pad := n - (5*a + 6*b)
  have hcard : Fintype.card (Layout a b pad) = Fintype.card (Fin n) := by
    simp [Layout, pad]
    omega
  let e := Fintype.equivOfCardEq hcard
  have hb := ((mixed a b pad).rename e).lower r hr alg T hT eps heps hhalf hz hp
  change ((1 - 2 * eps) / (1 - eps)) / (mixed a b pad).cap ≤ _ at hb
  rw [div_eq_mul_inv ((1 - 2 * eps) / (1 - eps)), mixed_cap_reciprocal] at hb
  exact hb

theorem lower_every_size {n : Nat} {S : Type*} [Fintype S] (r : S → ℚ) (hr : Law r)
    (alg : S → Tree (Query (Fin n)) F) (T : Nat) (hT : ∀ s, (zeroPath (alg s)).length ≤ T)
    (eps : ℚ) (heps : 0 ≤ eps) (hhalf : eps < 1 / 2)
    (hz : accept r alg (fun _ => false) ≤ eps)
    (hp : ∀ f : Table (Fin n), f ≠ (fun _ => false) → 1 - eps ≤ accept r alg f) :
    ((1 - 2 * eps) / (1 - eps)) * six^(n/6) ≤ (T : ℚ) := by
  simpa [blockGain] using lower_mixed 0 (n/6) (by omega) r hr alg T hT eps heps hhalf hz hp

theorem exchange_five_for_six (a b : Nat) :
    blockGain a b ≤ blockGain (a % 6) (b + 5*(a/6)) := by
  have hbase : five^6 ≤ six^5 := by norm_num [five, six]
  have hpow : (five^6)^(a/6) ≤ (six^5)^(a/6) :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num [five]) _) hbase _
  have ha : 0 ≤ five^(a%6) := pow_nonneg (by norm_num [five]) _
  have hb : 0 ≤ six^b := pow_nonneg (by norm_num [six]) _
  calc
    _ = five^(a%6) * (five^6)^(a/6) * six^b := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rfl
    _ ≤ five^(a%6) * (six^5)^(a/6) * six^b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow ha) hb
    _ = _ := by simp only [blockGain, ← pow_mul, pow_add]; ring

theorem six_candidates_dominate (n a b : Nat) (hfit : 5*a + 6*b ≤ n) :
    ∃ j < 6, 5*j ≤ n ∧
      5*j + 6*((n - 5*j)/6) ≤ n ∧
      blockGain a b ≤ blockGain j ((n - 5*j)/6) := by
  let j := a%6
  let k := b + 5*(a/6)
  have hs : 5*j + 6*k = 5*a + 6*b := by
    have h := Nat.mod_add_div a 6
    dsimp [j, k]
    omega
  have hj : j < 6 := Nat.mod_lt a (by decide)
  have hfit' : 5*j + 6*k ≤ n := hs.trans_le hfit
  refine ⟨j, hj, by omega, by omega, ?_⟩
  apply (exchange_five_for_six a b).trans
  unfold blockGain
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_right₀ (by norm_num [six]) (show k ≤ (n-5*j)/6 by omega)
  · exact pow_nonneg (by norm_num [five]) _

theorem full_field_grid (n : Nat) :
    Function.Bijective (fun (q : Query (Fin n)) i => OrbitAction.num (q i)) :=
  (Equiv.piCongrRight (fun _ : Fin n =>
    Equiv.ofBijective _ OrbitAction.coordinate_encoding)).bijective

theorem best_mixture_at_41 (a b : Nat) (h : 5*a + 6*b ≤ 41) :
    blockGain a b ≤ blockGain 1 6 := by
  obtain ⟨j, hj, _, _, hle⟩ := six_candidates_dominate 41 a b h
  have hh : ∀ i : Fin 6, blockGain i.val ((41-5*i.val)/6) ≤ blockGain 1 6 := by decide +kernel
  exact hle.trans (hh ⟨j,hj⟩)

theorem lower_at_41 {S : Type*} [Fintype S] (r : S → ℚ) (hr : Law r)
    (alg : S → Tree (Query (Fin 41)) F) (T : Nat) (hT : ∀ s, (zeroPath (alg s)).length ≤ T)
    (hz : accept r alg (fun _ => false) ≤ 1 / 3)
    (hp : ∀ f : Table (Fin 41), f ≠ (fun _ => false) → 2 / 3 ≤ accept r alg f) :
    30618 ≤ T := by
  have hhp (f : Table (Fin 41)) (hf : f ≠ (fun _ => false)) :
      1 - (1 / 3 : ℚ) ≤ accept r alg f := by
    convert hp f hf using 1
    norm_num
  have hb := lower_mixed 1 6 (by decide) r hr alg T hT (1 / 3) (by norm_num) (by norm_num) hz hhp
  by_contra! ht
  have hle : T ≤ 30617 := by omega
  have hle' : (T : ℚ) ≤ 30617 := by exact_mod_cast hle
  have hx : (30617 : ℚ) < ((1 - 2 * (1/3)) / (1 - (1/3))) * blockGain 1 6 := by
    norm_num [blockGain, five, six]
  exact (not_le_of_gt hx) (hb.trans hle')

end MixedOR
#print axioms MixedOR.eval_combine
#print axioms MixedOR.eval_relabel
#print axioms MixedOR.eval_all_true
#print axioms MixedOR.eval_flatten
#print axioms MixedOR.Hard.mix
#print axioms MixedOR.Hard.lower
#print axioms MixedOR.lower_mixed
#print axioms MixedOR.lower_every_size
#print axioms MixedOR.exchange_five_for_six
#print axioms MixedOR.six_candidates_dominate
#print axioms MixedOR.full_field_grid
#print axioms MixedOR.best_mixture_at_41
#print axioms MixedOR.lower_at_41
