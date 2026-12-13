import RootWitness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open scoped BigOperators

namespace UniformMLE

def gridSize (F : Type*) [Fintype F] (n : Nat) : Nat := (Fintype.card F)^n

def density (F : Type*) [Fintype F] (n : Nat) : ℚ :=
  (((Fintype.card F - 1)^n : Nat) : ℚ) / gridSize F n

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : Nat}

omit [Field F] [DecidableEq F] in
theorem grid_card : Fintype.card (Point F n) = gridSize F n := by simp [gridSize]

omit [DecidableEq F] in
theorem grid_pos : (0 : ℚ) < (gridSize F n : ℚ) := by
  exact_mod_cast (pow_pos (Fintype.card_pos (α := F)) n)

def misses (f : Table F n) : Nat := ∑ p : Point F n, if interpolate f p = 0 then 1 else 0

theorem counts_total (f : Table F n) : misses f + hits f = gridSize F n := by
  unfold misses hits
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _p : Point F n, (1 : Nat) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : interpolate f p = 0 <;> simp [hit, h]
    _ = _ := by simp [gridSize]

theorem miss_ratio_identity (f : Table F n) :
    (misses f : ℚ) / gridSize F n = 1 - (hits f : ℚ) / gridSize F n := by
  have h : (misses f : ℚ) + (hits f : ℚ) = gridSize F n := by exact_mod_cast counts_total f
  have he : (misses f : ℚ) = gridSize F n - (hits f : ℚ) := by linarith
  rw [he, sub_div, div_self (ne_of_gt grid_pos)]

theorem miss_ratio_bound (f : Table F n) (hf : ∃ x, f x ≠ 0) :
    (misses f : ℚ) / gridSize F n ≤ 1 - density F n := by
  rw [miss_ratio_identity]
  apply sub_le_sub_left
  have h : ((((Fintype.card F - 1)^n : Nat) : ℚ)) ≤ (hits f : ℚ) := by
    exact_mod_cast min_hits f hf
  exact div_le_div_of_nonneg_right h (le_of_lt grid_pos)

def sampleMisses (f : Table F n) (T : Nat) : Nat :=
  ∑ p : Fin T → Point F n, if ∀ i, interpolate f (p i) = 0 then 1 else 0

def uniformFailure (f : Table F n) (T : Nat) : ℚ :=
  (sampleMisses f T : ℚ) / ((gridSize F n : ℚ)^T)

theorem sample_miss_count (f : Table F n) (T : Nat) :
    sampleMisses f T = (misses f)^T := by
  unfold sampleMisses
  calc
    _ = ∑ p : Fin T → Point F n, ∏ i, (if interpolate f (p i) = 0 then (1 : Nat) else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Fintype.prod_boole]
      by_cases h : ∀ i, interpolate f (p i) = 0 <;> simp [h]
    _ = ∏ _i : Fin T, misses f :=
      (Fintype.prod_sum (fun (_i : Fin T) (p : Point F n) => if interpolate f p = 0 then 1 else 0)).symm
    _ = _ := by simp

theorem uniform_failure_formula (f : Table F n) (T : Nat) :
    uniformFailure f T = ((misses f : ℚ) / gridSize F n)^T := by
  simp only [uniformFailure, sample_miss_count, Nat.cast_pow, div_pow]

/-- Independent uniform queries, with zero false positives, over the full field grid. -/
theorem independent_failure_bound (f : Table F n) (hf : ∃ x, f x ≠ 0) (T : Nat) :
    uniformFailure f T ≤ (1 - density F n)^T := by
  rw [uniform_failure_formula]
  exact pow_le_pow_left₀ (by positivity) (miss_ratio_bound f hf) _

theorem boolean_singleton_failure (T : Nat) :
    uniformFailure (fun x : Vertex n => if ∀ i, x i = true then (1 : F) else 0) T =
      (1 - density F n)^T := by
  rw [uniform_failure_formula, miss_ratio_identity, boolean_sharp]
  rfl

theorem f3_density (n : Nat) : density (ZMod 3) n = (2 / 3 : ℚ)^n := by
  rw [density, gridSize, ZMod.card]
  norm_num [Nat.cast_pow, div_pow]

theorem f3_independent_failure {n : Nat} (f : Table (ZMod 3) n)
    (hf : ∃ x, f x ≠ 0) (T : Nat) :
    uniformFailure f T ≤ (1 - (2 / 3 : ℚ)^n)^T := by
  simpa only [f3_density] using independent_failure_bound f hf T

end UniformMLE
