import Budget3Data
import TripleChunk0
import TripleChunk1
import TripleChunk2
import TripleChunk3
import TripleChunk4
import TripleChunk5
set_option autoImplicit false
open scoped BigOperators
namespace SmallBatch
open RandomOR3 (Table Query)
namespace Budget3
theorem sorted_triple_check (a b c : Query) (hab : a ≤ b) (hbc : b ≤ c) :
    total [a,b,c] ≤ 572 := by
  fin_cases a
  · exact head0 b c hab hbc
  · exact head1 b c hab hbc
  · exact head2 b c hab hbc
  · exact head3 b c hab hbc
  · exact head4 b c hab hbc
  · exact head5 b c hab hbc
  · exact head6 b c hab hbc
  · exact head7 b c hab hbc
  · exact head8 b c hab hbc
  · exact head9 b c hab hbc
  · exact head10 b c hab hbc
  · exact head11 b c hab hbc
  · exact head12 b c hab hbc
  · exact head13 b c hab hbc
  · exact head14 b c hab hbc
  · exact head15 b c hab hbc
  · exact head16 b c hab hbc
  · exact head17 b c hab hbc
  · exact head18 b c hab hbc
  · exact head19 b c hab hbc
  · exact head20 b c hab hbc
  · exact head21 b c hab hbc
  · exact head22 b c hab hbc
  · exact head23 b c hab hbc
  · exact head24 b c hab hbc
  · exact head25 b c hab hbc
  · exact head26 b c hab hbc

private theorem perm_sum (a b : List Query) (h : a.Perm b) : total a = total b := by
  unfold total
  apply Finset.sum_congr rfl
  intro w _
  rw [hit_perm _ h]

theorem triple_check (a b c : Query) : total [a,b,c] ≤ 572 := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact sorted_triple_check a b c hab hbc
    · by_cases hac : a ≤ c
      · rw [perm_sum [a,b,c] [a,c,b] (List.Perm.cons _ (List.Perm.swap _ _ _))]
        exact sorted_triple_check a c b hac (le_of_not_ge hbc)
      · rw [perm_sum [a,b,c] [c,a,b] (List.perm_middle (a := c) (l₁ := [a,b]) (l₂ := []))]
        exact sorted_triple_check c a b (le_of_not_ge hac) hab
  · by_cases hac : a ≤ c
    · rw [perm_sum [a,b,c] [b,a,c] (List.Perm.swap _ _ _)]
      exact sorted_triple_check b a c (le_of_not_ge hab) hac
    · by_cases hbc : b ≤ c
      · rw [perm_sum [a,b,c] [b,c,a] (List.perm_middle (a := a) (l₁ := [b,c]) (l₂ := [])).symm]
        exact sorted_triple_check b c a hbc (le_of_not_ge hac)
      · rw [perm_sum [a,b,c] [c,b,a] (List.reverse_perm _).symm]
        exact sorted_triple_check c b a (le_of_not_ge hbc) (le_of_not_ge hab)

theorem complete_check (qs : List Query) (h : qs.length ≤ 3) : total qs ≤ 572 := by
  rcases qs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩
  · simp [total, hit, bit]
  · simpa [total, hit] using triple_check a a a
  · simpa [total, hit] using triple_check a b b
  · exact triple_check a b c
  · simp at h; omega

def cert : Certificate P W 3 594 572 where
  lists p := (tickets p).1
  tickets p := (tickets p).2
  worlds w := (worlds w).1
  adversary w := (worlds w).2
  positive_denominator := by decide
  cap_le := by decide
  lists_length := by decide +kernel
  ticket_total := by decide +kernel
  adversary_total := by decide +kernel
  nonzero := by decide +kernel
  primal := coverage_check
  dual := complete_check

end Budget3
end SmallBatch
