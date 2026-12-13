import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace PairExtension

theorem quadratic_weights_detect {K : Type} [Field K] (h3 : (3 : K) = 0) (u : K)
    (hu : u^2 = -1) (a b c d : Bool) :
    ((if a = true then u else 0) + (if b = true then 1+u else 0) +
      (if c = true then 1+u else 0) + (if d = true then -1 else 0)) ≠ 0 ↔
    a = true ∨ b = true ∨ c = true ∨ d = true := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu
    norm_num at hu
  have hu1 : u ≠ 1 := by
    intro h
    have hh : (1 : K) ≠ 0 := one_ne_zero
    apply hh
    rw [h] at hu
    linear_combination h3 - hu
  have hun : u ≠ -1 := by
    intro h
    have hh : (1 : K) ≠ 0 := one_ne_zero
    apply hh
    rw [h] at hu
    linear_combination h3 - hu
  cases a <;> cases b <;> cases c <;> cases d <;> simp
  all_goals
    intro hz
    first
    | exact hu0 hz
    | apply hun; linear_combination hz
    | apply hun; linear_combination h3 + u * h3 - hz
    | apply hu1; linear_combination hz
    | apply hu1; linear_combination u * h3 - hz
    | apply hu0; linear_combination u * h3 - hz
    | apply one_ne_zero (α := K); linear_combination h3 + u * h3 - hz
    | apply one_ne_zero (α := K); linear_combination hz - u * h3

theorem quadratic_corner_weights {K : Type} [Field K] (h3 : (3 : K) = 0) (u : K)
    (hu : u^2 = -1) :
    (1-u)*(1-u) = u ∧ (1-u)*u = 1+u ∧ u*(1-u) = 1+u ∧ u*u = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hu - u * h3
  · linear_combination -hu
  · linear_combination -hu
  · linear_combination hu


/-- In a characteristic-three field containing a square root of `-1`,
a single diagonal evaluation detects OR of all four Boolean values. -/
theorem quadratic_single_query {K : Type} [Field K] (h3 : (3 : K) = 0) (u : K)
    (hu : u^2 = -1) (A : (Fin 2 → Bool) → Bool) :
    (∑ x : Fin 2 → Bool, (if A x = true then (1 : K) else 0) *
      ∏ i : Fin 2, if x i = true then u else 1-u) ≠ 0 ↔ ∃ x, A x = true := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun b => Fin.cases b.1 (fun _ => b.2)
      invFun := fun x => (x 0, x 1)
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        funext i
        have hiVal : i.val = 0 ∨ i.val = 1 := by omega
        have hi : i = 0 ∨ i = 1 := hiVal.imp Fin.ext Fin.ext
        rcases hi with rfl | rfl <;> rfl }
  rw [← e.sum_comp (fun x => (if A x = true then (1 : K) else 0) *
    ∏ i : Fin 2, if x i = true then u else 1-u)]
  obtain ⟨h00, h01, h10, h11⟩ := quadratic_corner_weights h3 u hu
  have h0 (b c : Bool) : e (b,c) 0 = b := rfl
  have h1 (b c : Bool) : e (b,c) 1 = c := rfl
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_two,
    h0, h1, Bool.false_eq_true, ite_true, ite_false, h00, h01, h10, h11, ite_mul, one_mul, zero_mul]
  rw [show ((if A (e (true,true)) = true then -1 else 0) +
      (if A (e (true,false)) = true then 1+u else 0)) +
      ((if A (e (false,true)) = true then 1+u else 0) +
      (if A (e (false,false)) = true then u else 0)) =
      (if A (e (false,false)) = true then u else 0) +
      (if A (e (false,true)) = true then 1+u else 0) +
      (if A (e (true,false)) = true then 1+u else 0) +
      (if A (e (true,true)) = true then -1 else 0) by ac_rfl]
  rw [quadratic_weights_detect h3 u hu]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨e (false,false), h⟩
    · exact ⟨e (false,true), h⟩
    · exact ⟨e (true,false), h⟩
    · exact ⟨e (true,true), h⟩
  · rintro ⟨x,hx⟩
    obtain ⟨⟨a,b⟩, rfl⟩ := e.surjective x
    cases a <;> cases b <;> tauto

end PairExtension
