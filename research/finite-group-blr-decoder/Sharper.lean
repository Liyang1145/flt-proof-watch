import Decoder
import Mathlib.Tactic.Linarith

namespace BLR

private theorem distance_nat_sharpen {d n r : ℕ}
    (hs : 3 * d < n) (he : 9 * r < 2 * n ^ 2)
    (hq : 3 * d * n ≤ r + 6 * d ^ 2) : 11 * d < n := by
  by_contra! hk
  have hs' : 3 * (d : ℤ) ≤ n := by exact_mod_cast hs.le
  have he' : 9 * (r : ℤ) < 2 * (n : ℤ) ^ 2 := by exact_mod_cast he
  have hq' : 3 * (d : ℤ) * n ≤ r + 6 * (d : ℤ) ^ 2 := by exact_mod_cast hq
  have hk' : (n : ℤ) ≤ 11 * d := by exact_mod_cast hk
  have hd' : 0 ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
  have h₁ := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hs')
  have h₂ := mul_nonneg hd' (show 0 ≤ 12 * (d : ℤ) - n by linarith)
  nlinarith only [he', hq', h₁, h₂]

private theorem distance_nat_linear {d n r : ℕ}
    (hs : 11 * d < n) (hq : 3 * d * n ≤ r + 6 * d ^ 2) : 27 * d * n ≤ 11 * r := by
  have hs' : 11 * (d : ℤ) ≤ n := by exact_mod_cast hs.le
  have hq' : 3 * (d : ℤ) * n ≤ r + 6 * (d : ℤ) ^ 2 := by exact_mod_cast hq
  have hd' : 0 ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
  have hp := mul_nonneg hd' (sub_nonneg.mpr hs')
  exact_mod_cast (show 27 * (d : ℤ) * n ≤ 11 * r by nlinarith only [hq', hp])

variable {G : Type*} [AddGroup G] [Fintype G]

/-- The quadratic three-query count bound on the output of the executable decoder. -/
theorem decodedHom_distance_quadratic (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) :
    3 * distance f (decodedHom f h) * Fintype.card G ≤
      (badPairs f).card + 6 * distance f (decodedHom f h) ^ 2 :=
  additive_distance_quadratic f (decodedHom f h) (map_add (decodedHom f h))

/-- Below the threshold a readily checkable consequence of the quadratic bound is
distance strictly below one eleventh, not just one third. -/
theorem decodedHom_distance_lt_one_eleven (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) :
    11 * distance f (decodedHom f h) < Fintype.card G :=
  distance_nat_sharpen (decodedHom_distance_lt f h) h (decodedHom_distance_quadratic f h)

/-- The output distance fraction is at most 11/27 of the rejection fraction. -/
theorem decodedHom_distance_le_eleven_twenty_seven (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) :
    27 * distance f (decodedHom f h) * Fintype.card G ≤ 11 * (badPairs f).card :=
  distance_nat_linear (decodedHom_distance_lt_one_eleven f h) (decodedHom_distance_quadratic f h)

/-- There is exactly one homomorphism within distance strictly less than one third. -/
theorem existsUnique_decodedHom (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) :
    ∃! g : G →+ ZMod 2, 3 * distance f g < Fintype.card G :=
  ⟨decodedHom f h, decodedHom_distance_lt f h, fun g => decodedHom_unique f h g⟩

end BLR
