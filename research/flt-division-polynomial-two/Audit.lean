module

import DivisionPolynomialTwo
import ResultantTwo
import Mathlib.Data.ZMod.Basic

/-! # Axiom checks and a degree-drop regression for doubling -/

open Polynomial

namespace WeierstrassCurve
set_option linter.hashCommand false

#print axioms Δ_eq_mul_Φ_two_add_mul_ΨSq_two
#print axioms isCoprime_Φ_ΨSq_two
#print axioms discr_eq_zero_of_eval_Φ_ΨSq_two_eq_zero
#print axioms resultant_Φ_ΨSq_two_padded
#print axioms resultant_Φ_ΨSq_two
#print axioms isCoprime_Φ_ΨSq_two_iff_isUnit_Δ

private def charTwoCurve : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩

example : charTwoCurve.ΨSq 2 = 1 := by
  have h : (4 : ZMod 2) = 0 := by decide
  have hC : C (4 : ZMod 2) = 0 := by rw [h, map_zero]
  rw [ΨSq_two, Ψ₂Sq, hC]
  norm_num [charTwoCurve, b₂, b₄, b₆]

example : charTwoCurve.Δ = 1 := by
  have h : (-27 : ZMod 2) = 1 := by decide
  simpa [charTwoCurve, Δ, b₂, b₄, b₆, b₈] using h

example : (charTwoCurve.Φ 2).resultant (charTwoCurve.ΨSq 2) 4 3 = charTwoCurve.Δ ^ 2 :=
  charTwoCurve.resultant_Φ_ΨSq_two_padded

end WeierstrassCurve
