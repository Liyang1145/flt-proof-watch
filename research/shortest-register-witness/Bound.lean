import Prefix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis

namespace PrefixSurvivor

open scoped BigOperators

variable {A I J : Type}

def run (T : A → (I → ℚ) →ₗ[ℚ] (I → ℚ)) : List A → (I → ℚ) →ₗ[ℚ] (I → ℚ)
  | [] => LinearMap.id
  | a :: u => (run T u).comp (T a)

theorem run_append (T : A → (I → ℚ) →ₗ[ℚ] (I → ℚ))
    (u v : List A) (x : I → ℚ) :
    run T (u ++ v) x = run T v (run T u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simpa only [List.cons_append, run, LinearMap.comp_apply] using ih (T a x)

variable [Fintype I] [Fintype J]

noncomputable def mass (L : List A → (I → ℚ) →ₗ[ℚ] ℚ)
    (M : List A → (J → ℚ) →ₗ[ℚ] ℚ) :
    ((I × J) → ℚ) →ₗ[ℚ] (List A → ℚ) := by
  classical
  exact {
    toFun := fun z v => ∑ ij, z ij * (L v (Pi.single ij.1 1) * M v (Pi.single ij.2 1))
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum] }

theorem expansion [DecidableEq I] (L : (I → ℚ) →ₗ[ℚ] ℚ) (z : I → ℚ) :
    L z = ∑ i, z i * L (Pi.single i 1) := by
  classical
  have hz : (∑ i, z i • Pi.single i (1 : ℚ)) = z := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hz, map_sum]
  simp

theorem mass_pure (L : List A → (I → ℚ) →ₗ[ℚ] ℚ)
    (M : List A → (J → ℚ) →ₗ[ℚ] ℚ) (a : I → ℚ) (b : J → ℚ) (v : List A) :
    mass L M (fun ij => a ij.1 * b ij.2) v = L v a * M v b := by
  classical
  rw [expansion (L v) a, expansion (M v) b]
  simp only [mass, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem shortest_length_bound
    (T : A → (I → ℚ) →ₗ[ℚ] (I → ℚ)) (U : A → (J → ℚ) →ₗ[ℚ] (J → ℚ))
    (outT : (I → ℚ) →ₗ[ℚ] ℚ) (outU : (J → ℚ) →ₗ[ℚ] ℚ)
    (x : I → ℚ) (y : J → ℚ) (w : List A)
    (hw : outT (run T w x) * outU (run U w y) ≠ 0)
    (hs : ∀ v : List A, 0 < v.length → v.length < w.length →
      outT (run T v x) * outU (run U v y) = 0) :
    w.length ≤ Fintype.card I * Fintype.card J := by
  let F (v : List A) := outT (run T v x) * outU (run U v y)
  let L (v : List A) := outT.comp (run T v)
  let M (v : List A) := outU.comp (run U v)
  let Z (i : Fin w.length) (ij : I × J) :=
    run T (w.take (i.val+1)) x ij.1 * run U (w.take (i.val+1)) y ij.2
  have he : (mass L M ∘ Z) = fun (i : Fin w.length) v => F (w.take (i.val+1) ++ v) := by
    funext i v
    simpa [Function.comp_def, Z, F, run_append, L, M] using
      mass_pure L M (run T (w.take (i.val+1)) x) (run U (w.take (i.val+1)) y) v
  have h : LinearIndependent ℚ (mass L M ∘ Z) := he ▸ independent F w hw hs
  have d := LinearIndependent.fintype_card_le_finrank (LinearIndependent.of_comp (mass L M) h)
  simpa [Module.finrank_fintype_fun_eq_card] using d

#print axioms shortest_length_bound

end PrefixSurvivor
