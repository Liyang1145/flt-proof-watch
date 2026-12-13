import Registers

namespace PrefixSurvivor

private def shift (n : ℕ) [NeZero n] (_ : Unit) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun z j := z (j + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cycleStart (n : ℕ) [NeZero n] (j : Fin n) : ℚ := if j = 0 then 1 else 0

def twoThreeScore (w : List Unit) : ℚ :=
  run (shift 2) w (cycleStart 2) 0 * run (shift 3) w (cycleStart 3) 0

/-- The first positive length can attain the product dimension. The empty
word also has nonzero score, so it is essential to exclude it from minimality. -/
theorem product_six_sharp :
    twoThreeScore [] = 1 ∧
    twoThreeScore (List.replicate 6 ()) = 1 ∧
    ∀ w : List Unit, 0 < w.length → w.length < 6 → twoThreeScore w = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro w hpos hlt
  have heq : w = List.replicate w.length () :=
    List.eq_replicate_of_mem (fun u _ => Subsingleton.elim u ())
  have hs : w.length = 1 ∨ w.length = 2 ∨ w.length = 3 ∨ w.length = 4 ∨ w.length = 5 := by
    omega
  rw [heq]
  rcases hs with h | h | h | h | h <;> rw [h] <;> decide +kernel

#print axioms product_six_sharp

end PrefixSurvivor
