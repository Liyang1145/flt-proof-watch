module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resultant of the doubling polynomials

The Sylvester determinant gives an integral certificate. In particular, there is no
cancellation of a power of two, and no assumption that the denominator has degree three.
-/

@[expose] public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private lemma sylvester_four_three (f g : R[X]) :
    sylvester f g 4 3 =
      !![g.coeff 0, 0, 0, 0, f.coeff 0, 0, 0;
         g.coeff 1, g.coeff 0, 0, 0, f.coeff 1, f.coeff 0, 0;
         g.coeff 2, g.coeff 1, g.coeff 0, 0, f.coeff 2, f.coeff 1, f.coeff 0;
         g.coeff 3, g.coeff 2, g.coeff 1, g.coeff 0, f.coeff 3, f.coeff 2, f.coeff 1;
         0, g.coeff 3, g.coeff 2, g.coeff 1, f.coeff 4, f.coeff 3, f.coeff 2;
         0, 0, g.coeff 3, g.coeff 2, 0, f.coeff 4, f.coeff 3;
         0, 0, 0, g.coeff 3, 0, 0, f.coeff 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

-- Expand only one row at a time so zero entries eliminate minors before the next step.
private theorem det_two (a b c d : R) (h : 4 * d = a * c - b ^ 2) :
    (!![c, 0, 0, 0, -d, 0, 0;
        2 * b, c, 0, 0, -(2 * c), -d, 0;
        a, 2 * b, c, 0, -b, -(2 * c), -d;
        4, a, 2 * b, c, 0, -b, -(2 * c);
        0, 4, a, 2 * b, 1, 0, -b;
        0, 0, 4, a, 0, 1, 0;
        0, 0, 0, 4, 0, 0, 1] : Matrix (Fin 7) (Fin 7) R).det =
      (-a ^ 2 * d - 8 * b ^ 3 - 27 * c ^ 2 + 9 * a * b * c) ^ 2 := by
  simp [Matrix.det_succ_row_zero (n := 6),
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  simp [Matrix.det_succ_row_zero (n := 5), Fin.succAbove,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  simp [Matrix.det_succ_row_zero (n := 4), Fin.succAbove,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  simp [Matrix.det_succ_row_zero (n := 3), Fin.succAbove,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  simp [Matrix.det_fin_three, Fin.succAbove]
  linear_combination
    -4 * (3 * a ^ 2 * b * d + a ^ 2 * c ^ 2 - 20 * a * b ^ 2 * c - 8 * a * c * d +
      16 * b ^ 4 - 28 * b ^ 2 * d + 81 * b * c ^ 2 + 16 * d ^ 2) * h

/-- The padded doubling resultant is the square of the Weierstrass discriminant. -/
theorem resultant_Φ_ΨSq_two_padded :
    resultant (W.Φ 2) (W.ΨSq 2) 4 3 = W.Δ ^ 2 := by
  rw [resultant, sylvester_four_three, Φ_two, ΨSq_two, Ψ₂Sq, Δ]
  norm_num [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simpa only [neg_mul] using det_two W.b₂ W.b₄ W.b₆ W.b₈ W.b_relation

/-- Padding the second polynomial does not affect the result: the first is monic. -/
theorem resultant_Φ_ΨSq_two :
    resultant (W.Φ 2) (W.ΨSq 2) = W.Δ ^ 2 := by
  nontriviality R
  have hf : (W.Φ 2).natDegree = 4 := by rw [Φ_two]; compute_degree!
  have hcoeff : (W.Φ 2).coeff 4 = 1 := by rw [Φ_two]; compute_degree!
  have hg : (W.ΨSq 2).natDegree ≤ 3 := by rw [ΨSq_two, Ψ₂Sq]; compute_degree
  have h := resultant_add_right_deg (W.Φ 2) (W.ΨSq 2) 4 (W.ΨSq 2).natDegree
    (3 - (W.ΨSq 2).natDegree) le_rfl
  rw [Nat.add_sub_of_le hg, hcoeff, one_pow, one_mul] at h
  rw [hf, ← h, W.resultant_Φ_ΨSq_two_padded]

/-- The doubling polynomials are coprime exactly when the discriminant is a unit. -/
theorem isCoprime_Φ_ΨSq_two_iff_isUnit_Δ :
    IsCoprime (W.Φ 2) (W.ΨSq 2) ↔ IsUnit W.Δ := by
  have hf : (W.Φ 2).Monic := by rw [Φ_two]; monicity!
  rw [← isUnit_resultant_iff_isCoprime hf, W.resultant_Φ_ΨSq_two,
    isUnit_pow_iff (by decide : 2 ≠ 0)]

end WeierstrassCurve
