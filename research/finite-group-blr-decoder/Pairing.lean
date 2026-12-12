import BLRBase

/-! A counting bound on inconsistent votes, using only left translations in the domain. -/

namespace BLR

variable {G : Type*} [AddGroup G] [Fintype G]

/-- Each pair of unequal votes gives a rejection at one of two permutations of the
input pairs. Partitioning according to the first test avoids any double counting. -/
theorem vote_disagreement_le (f : G → ZMod 2) (x : G) :
    (Finset.univ.filter fun p : G × G => vote f x p.1 ≠ vote f x p.2).card ≤
      2 * (badPairs f).card := by
  -- Both comparisons use the same increment -y + z, carrying y to z and x + y to x + z.
  let shifted := Equiv.prodShear (Equiv.addLeft x) (fun y => Equiv.addLeft (-y))
  let plain := Equiv.prodShear (Equiv.refl G) (fun y => Equiv.addLeft (-y))
  rw [← Finset.card_filter_add_card_filter_not
    (fun p : G × G => f p.2 = f p.1 + f (-p.1 + p.2)), Nat.two_mul]
  apply Nat.add_le_add
  · refine Finset.card_le_card_of_injOn shifted ?_ shifted.injective.injOn
    rintro ⟨y, z⟩ hp
    obtain ⟨hd, hplain⟩ := Finset.mem_filter.mp hp
    apply (mem_badPairs f (x + y) (-y + z)).mpr
    intro hshifted
    rw [add_assoc, add_neg_cancel_left] at hshifted
    apply (Finset.mem_filter.mp hd).2
    change f (x + y) - f y = f (x + z) - f z
    rw [hshifted, hplain, add_sub_add_right_eq_sub]
  · refine Finset.card_le_card_of_injOn plain ?_ plain.injective.injOn
    rintro ⟨y, z⟩ hp
    apply (mem_badPairs f y (-y + z)).mpr
    rw [add_neg_cancel_left]
    exact (Finset.mem_filter.mp hp).2

end BLR
