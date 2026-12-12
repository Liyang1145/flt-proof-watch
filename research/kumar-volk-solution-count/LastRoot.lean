import Mathlib.RingTheory.RootsOfUnity.Complex

set_option warningAsError true

namespace KumarVolk

/-- The last coordinate has exactly one choice at zero and exactly `m` otherwise. -/
theorem card_pow_fiber {m : ℕ} (hm : 0 < m) (c : ℂ) :
    Nat.card {z : ℂ // z ^ m = c} = if c = 0 then 1 else m := by
  classical
  split_ifs with hc
  · subst c
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨0, zero_pow hm.ne'⟩, fun z => Subtype.ext (eq_zero_of_pow_eq_zero z.2)⟩
  · have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
    have he : ∃ z : ℂ, z ^ m = c := by
      refine ⟨Complex.exp (Complex.log c / m), ?_⟩
      rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
        Complex.exp_log hc]
    rw [Nat.subtype_card (Polynomial.nthRoots m c).toFinset
      (fun z => Multiset.mem_toFinset.trans (Polynomial.mem_nthRoots hm)),
      Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hc), hζ.card_nthRoots]
    simp only [he, ↓reduceIte]

theorem pow_fiber_nonempty_finite {m : ℕ} (hm : 0 < m) (c : ℂ) :
    Nonempty {z : ℂ // z ^ m = c} ∧ Finite {z : ℂ // z ^ m = c} := by
  rw [← Nat.card_pos_iff, card_pow_fiber hm]
  split
  · exact Nat.zero_lt_one
  · exact hm

end KumarVolk
#print axioms KumarVolk.card_pow_fiber
#print axioms KumarVolk.pow_fiber_nonempty_finite
