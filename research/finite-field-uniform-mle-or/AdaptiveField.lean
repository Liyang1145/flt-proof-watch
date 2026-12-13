import AdaptiveCore
import OneQueryMinimax

set_option autoImplicit false
open scoped BigOperators

namespace UniformMLE

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : Nat}

/-- The root witness distribution hits each legal query with exactly the same mass. -/
theorem root_probability (p : Point F n) :
    (∑ r : Point F n, uniform r * AdaptiveOR.hitWeight (interpolate (rootTable r) p)) =
      density F n := by
  have hb (a : F) : (AdaptiveOR.hitWeight a : ℚ) = (hit a : ℚ) := by
    by_cases h : a = 0 <;> simp [AdaptiveOR.hitWeight, hit, h]
  simp only [uniform, hb, ← Finset.mul_sum, ← Nat.cast_sum, fixed_query_root_hits, density,
    div_eq_mul_inv]
  rw [mul_comm]

def adaptiveAccept {S : Type*} [Fintype S] (r : S → ℚ)
    (alg : S → AdaptiveOR.Tree (Point F n) F) (f : Table F n) : ℚ :=
  AdaptiveOR.approval r alg (interpolate f)

omit [Fintype F] [DecidableEq F] in
theorem adaptive_zero {S : Type*} [Fintype S] (r : S → ℚ)
    (alg : S → AdaptiveOR.Tree (Point F n) F) :
    adaptiveAccept r alg (fun _ => 0) = AdaptiveOR.approval r alg (fun _ => 0) := by
  unfold adaptiveAccept
  congr 1
  funext p
  simp [interpolate]

omit [DecidableEq F] in
theorem density_pos : 0 < density F n := by
  unfold density
  apply div_pos _ grid_pos
  exact_mod_cast (pow_pos (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))) n)

/-- Matching exponential rate on field-valued tables, for constant two-sided
error. This adversary is not in general Boolean-valued. -/
theorem field_adaptive_lower {S : Type*} [Fintype S] (r : S → ℚ) (hr : AdaptiveOR.Law r)
    (alg : S → AdaptiveOR.Tree (Point F n) F) (T : Nat)
    (hT : ∀ s, (AdaptiveOR.zeroPath (alg s)).length ≤ T)
    (eps : ℚ) (heps : 0 ≤ eps) (hhalf : eps < 1 / 2)
    (hz : adaptiveAccept r alg (fun _ => 0) ≤ eps)
    (hp : ∀ f : Table F n, (∃ x, f x ≠ 0) → 1 - eps ≤ adaptiveAccept r alg f) :
    ((1 - 2 * eps) / (1 - eps)) / density F n ≤ (T : ℚ) := by
  let e := adaptiveAccept r alg (fun _ => 0)
  let p := density F n
  have hw : AdaptiveOR.Law (uniform (F := F) (n := n)) := uniform_law
  have he : e ≤ eps := hz
  have hE : 0 < 1 - e := by linarith
  have hEP : 0 < 1 - eps := by linarith
  have lower : 1 - eps ≤ ∑ x : Point F n, uniform x * adaptiveAccept r alg (rootTable x) := by
    calc
      _ = (∑ x : Point F n, uniform x) * (1 - eps) := by rw [hw.2, one_mul]
      _ = ∑ x : Point F n, uniform x * (1 - eps) := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hp _ (root_nonzero x)) (hw.1 x)
  have upper :
      (∑ x : Point F n, uniform x * adaptiveAccept r alg (rootTable x)) ≤
        e + (1-e) * ((T : ℚ) * p) := by
    have h := AdaptiveOR.adaptive_average uniform hw
      (fun x : Point F n => interpolate (rootTable x)) p (le_of_lt density_pos)
        (fun q => le_of_eq (root_probability q)) r hr alg T hT
    unfold e
    rw [adaptive_zero]
    exact h
  have hb : (1 - eps - e) / (1 - e) ≤ (T : ℚ) * p := by
    apply (div_le_iff₀ hE).2
    nlinarith only [lower.trans upper]
  have hc : (1 - 2 * eps) / (1 - eps) ≤ (1 - eps - e) / (1 - e) := by
    apply (div_le_div_iff₀ hEP hE).2
    nlinarith only [mul_nonneg heps (sub_nonneg.mpr he)]
  exact (div_le_iff₀ density_pos).2 (hc.trans hb)

/-- A concrete sufficient query budget for error at most one third, also
valid for Boolean-output tables. There are no false positives. -/
theorem uniform_one_third (f : Table F n) (hf : ∃ x, f x ≠ 0) (T : Nat)
    (hT : 2 ≤ (T : ℚ) * density F n) :
    uniformFailure f T ≤ 1 / 3 := by
  let p := density F n
  have hpos : 0 ≤ p := le_of_lt density_pos
  have hle : p ≤ 1 := by
    unfold p density
    apply (div_le_one grid_pos).2
    have hc : (Fintype.card F - 1)^n ≤ gridSize F n := by
      unfold gridSize
      exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
    exact_mod_cast hc
  have hBern (k : Nat) : 1 + (k : ℚ) * p ≤ (1 + p)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        _ ≤ (1 + (k : ℚ) * p) * (1 + p) := by
          push_cast
          nlinarith only [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg p)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)
  have hthree : (3 : ℚ) ≤ (1 + p)^T := (by linarith only [hT] : (3 : ℚ) ≤ 1 + (T : ℚ) * p).trans (hBern T)
  have hnon : 0 ≤ (1 - p)^T := pow_nonneg (sub_nonneg.mpr hle) _
  have hmul : (1 - p)^T * (1 + p)^T ≤ 1 := by
    calc
      _ = ((1 - p) * (1 + p))^T := (mul_pow _ _ _).symm
      _ ≤ (1 : ℚ)^T := by
        apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hle) (by linarith))
        nlinarith only [sq_nonneg p]
      _ = _ := by simp
  have hbound : (1 - p)^T ≤ 1 / 3 := (le_div_iff₀ (by norm_num : (0 : ℚ) < 3)).2
    ((mul_le_mul_of_nonneg_left hthree hnon).trans hmul)
  exact (independent_failure_bound f hf T).trans hbound

theorem field_lower_one_third {S : Type*} [Fintype S] (r : S → ℚ) (hr : AdaptiveOR.Law r)
    (alg : S → AdaptiveOR.Tree (Point F n) F) (T : Nat)
    (hT : ∀ s, (AdaptiveOR.zeroPath (alg s)).length ≤ T)
    (hz : adaptiveAccept r alg (fun _ => 0) ≤ 1 / 3)
    (hp : ∀ f : Table F n, (∃ x, f x ≠ 0) → 2 / 3 ≤ adaptiveAccept r alg f) :
    (1 / 2) / density F n ≤ (T : ℚ) := by
  have hh (f : Table F n) (hf : ∃ x, f x ≠ 0) :
      1 - (1 / 3 : ℚ) ≤ adaptiveAccept r alg f := by
    convert hp f hf using 1
    norm_num
  have ht := field_adaptive_lower r hr alg T hT (1 / 3) (by norm_num) (by norm_num) hz hh
  convert ht using 1
  norm_num

end UniformMLE

#print axioms UniformMLE.root_probability
#print axioms UniformMLE.field_adaptive_lower
#print axioms UniformMLE.uniform_one_third
#print axioms UniformMLE.field_lower_one_third
