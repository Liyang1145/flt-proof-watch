import Family

/-! Checked concrete members of the family and a boundary of this construction. -/
namespace GrayPrime.Examples

open PairOR

local instance fact11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance fact19 : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance fact67 : Fact (Nat.Prime 67) := ⟨by decide⟩
local instance fact131 : Fact (Nat.Prime 131) := ⟨by decide⟩

theorem eleven_seven (q : ℕ) :
    (∃ z : Fin q → Fin 7 → ZMod 11, IsDetector z) ↔ 13 ≤ q := by
  simpa [cost] using fixed_iff (p := 11) (a := 3) (by decide) (by decide) 7 q

theorem nineteen_eight (q : ℕ) :
    (∃ z : Fin q → Fin 8 → ZMod 19, IsDetector z) ↔ 15 ≤ q := by
  simpa [cost] using fixed_iff (p := 19) (a := 4) (by decide) (by decide) 8 q

theorem sixty_seven_eight (q : ℕ) :
    (∃ z : Fin q → Fin 8 → ZMod 67, IsDetector z) ↔ 4 ≤ q := by
  simpa [cost] using fixed_iff (p := 67) (a := 6) (by decide) (by decide) 8 q

theorem one_thirty_one_nine (q : ℕ) :
    (∃ z : Fin q → Fin 9 → ZMod 131, IsDetector z) ↔ 4 ≤ q := by
  simpa [cost] using fixed_iff (p := 131) (a := 7) (by decide) (by decide) 9 q

/-- At a=2 both forbidden residues lie outside the square orbit, so the
particular square-coset construction cannot be extended indiscriminately. -/
theorem seven_square_obstruction : ∀ r : ZMod 7, ∀ i : Fin 3,
    (r^2)^i.val ≠ -1 ∧ (r^2)^i.val ≠ -2 := by decide +kernel

#print axioms GrayPrime.two_residue_orbit
#print axioms GrayTail.bounded_kernel
#print axioms GrayPrime.exists_optimal_family
#print axioms GrayPrime.adaptive_iff
#print axioms GrayPrime.fixed_iff
#print axioms nineteen_eight
#print axioms sixty_seven_eight
#print axioms one_thirty_one_nine
#print axioms seven_square_obstruction

end GrayPrime.Examples
