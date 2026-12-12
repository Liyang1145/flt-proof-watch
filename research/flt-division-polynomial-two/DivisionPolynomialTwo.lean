module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A discriminant Bézout certificate for doubling

The doubling polynomials `Φ 2` and `ΨSq 2` generate an ideal containing
the discriminant. The certificate is integral: it also applies where
the leading coefficient of the denominator vanishes.
-/

@[expose] public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The doubling polynomials admit this integral Bézout combination equal to the
discriminant, without any assumption on the characteristic or on the discriminant. -/
theorem Δ_eq_mul_Φ_two_add_mul_ΨSq_two :
    C W.Δ =
      (C W.b₂ ^ 2 - 8 * C W.b₂ * X - 32 * C W.b₄ - 48 * X ^ 2) * W.Φ 2 +
      (12 * X ^ 3 - C W.b₂ * X ^ 2 - 10 * C W.b₄ * X + C W.b₂ * C W.b₄ -
        27 * C W.b₆) * W.ΨSq 2 := by
  have h := congrArg (C : R →+* R[X]) W.b_relation
  rw [W.Φ_two, W.ΨSq_two, Ψ₂Sq, Δ]
  simp only [map_ofNat, map_mul, map_sub, map_pow, map_add, map_neg] at h ⊢
  linear_combination -2 * (C W.b₂ * X + 4 * C W.b₄ + 6 * X ^ 2) * h

/-- If the discriminant is a unit, the doubling polynomials are coprime.
This applies to all commutative rings, including in characteristic two. -/
theorem isCoprime_Φ_ΨSq_two (hΔ : IsUnit W.Δ) : IsCoprime (W.Φ 2) (W.ΨSq 2) := by
  apply Ideal.mem_span_pair.mp
  apply (Ideal.eq_top_iff_one _).mp
  refine Ideal.eq_top_of_isUnit_mem _ ?_ (hΔ.map (C : R →+* R[X]))
  exact Ideal.mem_span_pair.mpr ⟨_, _, W.Δ_eq_mul_Φ_two_add_mul_ΨSq_two.symm⟩

/-- A common affine zero of the two doubling polynomials forces the discriminant to vanish. -/
theorem discr_eq_zero_of_eval_Φ_ΨSq_two_eq_zero {x : R}
    (hf : (W.Φ 2).eval x = 0) (hg : (W.ΨSq 2).eval x = 0) : W.Δ = 0 := by
  have he := congrArg (eval x) W.Δ_eq_mul_Φ_two_add_mul_ΨSq_two
  simpa only [eval_add, eval_mul, eval_C, hf, hg, mul_zero, zero_add] using he

end WeierstrassCurve
