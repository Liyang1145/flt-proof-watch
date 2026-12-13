import UniformSampling

set_option autoImplicit false
open scoped BigOperators

namespace UniformMLE

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : Nat}

def Law (d : Point F n → ℚ) : Prop := (∀ p, 0 ≤ d p) ∧ (∑ p, d p) = 1

def detectScore (d : Point F n → ℚ) (f : Table F n) : ℚ :=
  ∑ p, d p * (hit (interpolate f p) : ℚ)

def uniform (_p : Point F n) : ℚ := (gridSize F n : ℚ)⁻¹

omit [DecidableEq F] in
theorem uniform_law : Law (uniform (F := F) (n := n)) := by
  constructor
  · intro p
    exact inv_nonneg.mpr (le_of_lt grid_pos)
  · simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, grid_card]
    exact mul_inv_cancel₀ (ne_of_gt grid_pos)

theorem uniform_score (f : Table F n) : detectScore uniform f = (hits f : ℚ) / gridSize F n := by
  simp only [detectScore, uniform, ← Finset.mul_sum, ← Nat.cast_sum, hits, div_eq_mul_inv]
  rw [mul_comm]

theorem uniform_guarantee (f : Table F n) (hf : ∃ x, f x ≠ 0) :
    density F n ≤ detectScore uniform f := by
  rw [uniform_score]
  have h : (((Fintype.card F - 1)^n : Nat) : ℚ) ≤ (hits f : ℚ) := by exact_mod_cast min_hits f hf
  exact div_le_div_of_nonneg_right h (le_of_lt grid_pos)

theorem dual_average (d : Point F n → ℚ) (hd : Law d) :
    (∑ r : Point F n, detectScore d (rootTable r)) =
      (((Fintype.card F - 1)^n : Nat) : ℚ) := by
  unfold detectScore
  rw [Finset.sum_comm]
  calc
    _ = ∑ p : Point F n, d p * (∑ r : Point F n, (hit (interpolate (rootTable r) p) : ℚ)) := by
      simp only [Finset.mul_sum]
    _ = ∑ p : Point F n, d p * (((Fintype.card F - 1)^n : Nat) : ℚ) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Nat.cast_sum, fixed_query_root_hits]
    _ = _ := by rw [← Finset.sum_mul, hd.2, one_mul]

theorem no_better_detector (d : Point F n → ℚ) (hd : Law d) (c : ℚ)
    (hc : ∀ f : Table F n, (∃ x, f x ≠ 0) → c ≤ detectScore d f) : c ≤ density F n := by
  apply (le_div_iff₀ grid_pos).2
  calc
    c * (gridSize F n : ℚ) = ∑ _r : Point F n, c := by
      simp [nsmul_eq_mul, gridSize, mul_comm]
    _ ≤ ∑ r : Point F n, detectScore d (rootTable r) :=
      Finset.sum_le_sum fun r _ => hc (rootTable r) (root_nonzero r)
    _ = _ := dual_average d hd

def acceptance (d : Point F n → ℚ) (a : Point F n → F → ℚ) (f : Table F n) : ℚ :=
  ∑ p, d p * a p (interpolate f p)

def Valid (d : Point F n → ℚ) (a : Point F n → F → ℚ) : Prop :=
  Law d ∧ (∀ p y, 0 ≤ a p y ∧ a p y ≤ 1) ∧ acceptance d a (fun _ => 0) = 0

theorem postprocessing_bound (d : Point F n → ℚ) (a : Point F n → F → ℚ)
    (hv : Valid d a) (f : Table F n) : acceptance d a f ≤ detectScore d f := by
  have hz (p : Point F n) : d p * a p 0 = 0 := by
    have hs : (∑ q : Point F n, d q * a q 0) = 0 := by
      simpa [acceptance, interpolate] using hv.2.2
    apply le_antisymm _ (mul_nonneg (hv.1.1 p) (hv.2.1 p 0).1)
    exact (Finset.single_le_sum (f := fun q : Point F n => d q * a q 0)
      (fun q _ => mul_nonneg (hv.1.1 q) (hv.2.1 q 0).1) (Finset.mem_univ p)).trans_eq hs
  unfold acceptance detectScore
  apply Finset.sum_le_sum
  intro p _
  by_cases h : interpolate f p = 0
  · simp [h, hit, hz]
  · simpa [hit,h] using
      mul_le_mul_of_nonneg_left (hv.2.1 p (interpolate f p)).2 (hv.1.1 p)

def reportHit (_p : Point F n) (y : F) : ℚ := hit y

/-- The exact one-query minimax value for field-valued tables. For the smaller
class of Boolean-valued tables only the lower guarantee transfers. -/
theorem one_query_minimax :
    IsGreatest {c : ℚ | ∃ (d : Point F n → ℚ) (a : Point F n → F → ℚ),
      Valid d a ∧ ∀ f : Table F n, (∃ x, f x ≠ 0) → c ≤ acceptance d a f} (density F n) := by
  refine ⟨⟨uniform, reportHit, ?_, ?_⟩, ?_⟩
  · refine ⟨uniform_law, ?_, ?_⟩
    · intro p y
      by_cases h : y = 0 <;> simp [reportHit, hit, h]
    · simp [acceptance, reportHit, hit, interpolate]
  · intro f hf
    exact uniform_guarantee f hf
  · rintro c ⟨d, a, hv, hc⟩
    exact no_better_detector d hv.1 c fun f hf => (hc f hf).trans (postprocessing_bound d a hv f)

end UniformMLE

#print axioms UniformMLE.interpolate_on_vertices
#print axioms UniformMLE.min_hits
#print axioms UniformMLE.root_interpolation
#print axioms UniformMLE.fixed_query_root_hits
#print axioms UniformMLE.boolean_singleton_failure
#print axioms UniformMLE.f3_independent_failure
#print axioms UniformMLE.one_query_minimax
