import ProofChunks

namespace Affine25
open Finset

theorem allRows_spec (i : P) : i ∈ allRows.toFinset ↔ i ≠ 10 ∧ i ≠ 19 := by
  revert i
  decide +kernel

theorem search_bound (B : Finset P) (bv : BitVec 25) (bc : BitVec 30)
    (hbv : decode bv = B) (hbc : decode bc = cols B) (hd : Disjoint ar B)
    (hchoice : (bv,bc) ∈ choices) (t : Finset P)
    (ht : ¬ (10 ∈ t ∨ 19 ∈ t ∨ 22 ∈ cols t)) :
    (rect t (cols t) \ (rect ar ac ∪ rect B (cols B))).card ≤ 52 := by
  have h₁ : 10 ∉ t := fun h => ht (Or.inl h)
  have h₂ : 19 ∉ t := fun h => ht (Or.inr (Or.inl h))
  have h₃ : 22 ∉ cols t := fun h => ht (Or.inr (Or.inr h))
  have hC : decode (BitVec.allOnes 30) = cols (decode (0#25)) := by decide +kernel
  have hsmall : decode (0#25) ⊆ t := by
    rw [show decode (0#25) = ∅ by decide +kernel]
    exact empty_subset _
  have hbig : t ⊆ decode (0#25) ∪ allRows.toFinset := by
    intro i hi
    apply mem_union_right
    rw [allRows_spec]
    exact ⟨fun e => h₁ (e ▸ hi),fun e => h₂ (e ▸ hi)⟩
  exact search_sound B bv bc hbv hbc hd hchoice t h₃ allRows 0
    (BitVec.allOnes 30) hC hsmall hbig rootChecked

theorem certifiedAffine :
    ∀ B : Finset P, (B = {2,7} ∨ B = {2,8} ∨ B = {2,9} ∨ B = {2,11} ∨
      B = {2,14} ∨ B = {2,18}) →
      ∀ s : Finset P, ¬ (10 ∈ s ∨ 19 ∈ s ∨ 22 ∈ cols s) →
        (rect s (cols s) \ (rect ar ac ∪ rect B (cols B))).card ≤ 52 := by
  intro B hB s hs
  rcases hB with rfl|rfl|rfl|rfl|rfl|rfl
  · exact search_bound _ 132#25 959834939#30
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hs
  · exact search_bound _ 260#25 951936883#30
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hs
  · exact search_bound _ 516#25 967634539#30
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hs
  · exact search_bound _ 2052#25 893218169#30
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hs
  · exact search_bound _ 16388#25 899279723#30
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hs
  · exact search_bound _ 262148#25 764800851#30
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hs

end Affine25

theorem OG.S43cb0a68d6a2f3f3c9fd49657d242ddf : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let P := Fin 25
let J := Fin 30
let c := fun s : Finset P => Finset.univ.filter fun j : J => ∀ i ∈ s, (M.getD i.val 0).testBit j.val = false
let A : Finset (P × J) := ({0,1,5,6,13,23} : Finset P) ×ˢ ({2,4,7,8,12,19,23,24,28} : Finset J)
∀ B : Finset P, (B = {2,7} ∨ B = {2,8} ∨ B = {2,9} ∨ B = {2,11} ∨ B = {2,14} ∨ B = {2,18}) →
  ∀ s : Finset P, ¬(10 ∈ s ∨ 19 ∈ s ∨ 22 ∈ c s) → ((s ×ˢ c s) \ (A ∪ (B ×ˢ c B))).card ≤ 52 := by
  exact Affine25.certifiedAffine

#print axioms OG.S43cb0a68d6a2f3f3c9fd49657d242ddf
