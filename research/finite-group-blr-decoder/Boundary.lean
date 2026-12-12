import Decoder

/-! The strict threshold is sharp over finite groups. The example group has
order three, so this does not assert sharpness on Boolean cubes. -/

namespace BLR

/-- The indicator of the nonzero elements of the group of order three. -/
def boundaryExample (x : ZMod 3) : ZMod 2 := if x = 0 then 0 else 1

/-- Exactly the two nonzero diagonal pairs reject. -/
theorem boundary_badPairs :
    badPairs boundaryExample = {(1, 1), (2, 2)} := by decide

/-- The rejection fraction is exactly 2/9. -/
theorem boundary_rejection :
    (badPairs boundaryExample).card = 2 ∧
    9 * (badPairs boundaryExample).card = 2 * Fintype.card (ZMod 3) ^ 2 := by decide

/-- At each input there is a unique strict majority, and it returns the original value. -/
theorem boundary_majority_iff : ∀ (x : ZMod 3) (c : ZMod 2),
    2 * (badVotes boundaryExample x c).card < Fintype.card (ZMod 3) ↔
      c = boundaryExample x := by decide

/-- Every row has at most one third dissent, with equality at input one. -/
theorem boundary_dissent :
    (∀ x, 3 * (badVotes boundaryExample x (boundaryExample x)).card ≤ Fintype.card (ZMod 3)) ∧
    3 * (badVotes boundaryExample 1 (boundaryExample 1)).card = Fintype.card (ZMod 3) := by
  decide

/-- The executable decoder leaves this input unchanged. -/
theorem boundary_decoder : decoder boundaryExample = boundaryExample := by
  funext x
  revert x
  decide

/-- A concrete failure of the conclusion of `decoder_add` at the endpoint. -/
theorem boundary_decoder_not_additive :
    decoder boundaryExample (1 + 1) ≠ decoder boundaryExample 1 + decoder boundaryExample 1 := by
  rw [boundary_decoder]
  decide

/-- Even a tie-free majority decoder need not be additive at equality. -/
theorem boundary_no_additive_majority :
    ¬ ∃ g : ZMod 3 →+ ZMod 2,
      ∀ x, 2 * (badVotes boundaryExample x (g x)).card < Fintype.card (ZMod 3) := by
  rintro ⟨g, hg⟩
  have heq (x : ZMod 3) := (boundary_majority_iff x (g x)).mp (hg x)
  have h := g.map_add 1 1
  rw [heq, heq] at h
  exact boundary_decoder_not_additive (by rw [boundary_decoder]; exact h)

/-- At equality even the nearest additive function differs on two of three inputs. -/
theorem boundary_distance (g : ZMod 3 →+ ZMod 2) : distance boundaryExample g = 2 := by
  have h : g 1 + g 1 + g 1 = 0 := by
    rw [← map_add, ← map_add, show (1 + 1 + 1 : ZMod 3) = 0 by decide, map_zero]
  have h₁ := (by decide : ∀ c : ZMod 2, c + c + c = 0 → c = 0) _ h
  have hzero : (g : ZMod 3 → ZMod 2) = fun _ => 0 := by
    funext x
    rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 1 + 1) x with rfl | rfl | rfl
    · exact g.map_zero
    · exact h₁
    · rw [map_add, h₁, add_zero]
  rw [hzero]
  decide

end BLR
