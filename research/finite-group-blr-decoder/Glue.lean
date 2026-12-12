import BLRBase

namespace BLR

variable {G : Type*} [AddGroup G] [Fintype G]

/-- If each proposed value gets strictly more than two thirds of the votes, the
proposed function is additive. The domain need not be commutative. -/
theorem additive_of_badVotes_lt (f g : G → ZMod 2)
    (h : ∀ x, 3 * (badVotes f x (g x)).card < Fintype.card G) (x z : G) :
    g (x + z) = g x + g z := by
  classical
  let B := fun u => badVotes f u (g u)
  -- Pull back the bad votes for x along y ↦ z + y, preserving their count.
  let A := (B x).map (Equiv.addLeft z).symm.toEmbedding
  have hsmall : (A ∪ B z ∪ B (x + z)).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ]
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
    dsimp only [A, B]
    rw [Finset.card_map]
    have hx := h x
    have hz := h z
    have hxz := h (x + z)
    omega
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  simp only [A, B, Finset.mem_union, Finset.mem_map_equiv, Equiv.symm_symm,
    Equiv.coe_addLeft, mem_badVotes, not_or, not_ne_iff] at hy
  obtain ⟨⟨hx, hz⟩, hxz⟩ := hy
  rw [← hxz, ← hx, ← hz, vote, vote, vote, add_assoc, sub_add_sub_cancel]

end BLR
