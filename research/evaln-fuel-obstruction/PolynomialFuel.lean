import EvalnFuel
import Mathlib.Analysis.SpecificLimits.Normed

namespace EvalnFuel
open Filter

theorem eventually_poly_lt_pow_two (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ d < 2 ^ n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d one_lt_two).const_mul ((C : ℝ) * 2)
  have hh := h.eventually_lt_const (show (C : ℝ) * 2 * 0 < 1 by simp)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hh] with n hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_succ, Nat.cast_add,
    Nat.cast_one, mul_right_comm, mul_lt_mul_iff_left₀ zero_lt_two] at hn
  exact_mod_cast hn

/-- For all sufficiently large lengths, every code and injective binary encoding
have an input on which every polynomially bounded numerical fuel budget fails. -/
theorem eventually_exists_timeout (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (c : Nat.Partrec.Code) (enc : (Fin n → Bool) → ℕ),
      Function.Injective enc → ∃ w, ∀ k ≤ C * (n + 1) ^ d,
        Nat.Partrec.Code.evaln k c (enc w) = none := by
  filter_upwards [eventually_poly_lt_pow_two C d] with n hn c enc henc
  by_contra! hall
  apply hn.not_ge
  apply binary_fuel_lower_bound n _ c enc henc
  intro w
  obtain ⟨k, hk, ho⟩ := hall w
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ho
  exact ⟨v, Nat.Partrec.Code.evaln_mono hk hv⟩

end EvalnFuel
