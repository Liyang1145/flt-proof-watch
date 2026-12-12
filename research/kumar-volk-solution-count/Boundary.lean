import Count

set_option warningAsError true

open scoped BigOperators

namespace KumarVolk

/-- With two variables, the anchor is one and the last coordinate squares to -1. -/
theorem two_variables_count : Fintype.card (DerivativeSolution 0) = 2 := by
  classical
  have hz : (Finset.univ.filter fun u : Prefix 0 => fiberValue u = 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u h
    have h0 : fiberValue u = 0 := (Finset.mem_filter.mp h).2
    norm_num [fiberValue] at h0
  rw [solution_card_exact]
  dsimp only
  rw [hz]
  decide

/-- With three variables, the prefix -1 has a single last value, rather than
three. The other prefix contributes three distinct solutions. -/
theorem three_variables_count : Fintype.card (DerivativeSolution 1) = 4 := by
  classical
  let u0 : Prefix 1 := fun _ => ⟨-1, by norm_num⟩
  have hz : (Finset.univ.filter fun u : Prefix 1 => fiberValue u = 0) = {u0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hu
      funext i
      apply Subtype.ext
      have hi : i = 0 := Fin.eq_zero i
      subst i
      change (u 0 : ℂ) = -1
      simp only [fiberValue, Fin.sum_univ_one] at hu
      linear_combination -hu
    · rintro rfl
      norm_num [fiberValue, u0, Fin.sum_univ_one]
  rw [solution_card_exact]
  norm_num [hz]

end KumarVolk
