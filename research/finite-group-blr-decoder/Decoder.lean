import Pairing
import Majority
import Glue
import Distance

/-! The executable majority decoder, reconstructed from exact finite counts. -/

namespace BLR

variable {G : Type*} [AddGroup G] [Fintype G]

/-- Select a more frequent value of the two possible votes (breaking ties toward zero). -/
def decoder (f : G → ZMod 2) (x : G) : ZMod 2 :=
  BLRDecoder.majority (vote f x)

/-- Below rejection fraction 2/9, fewer than one third of the votes disagree with the
decoded value at any individual input. -/
theorem decoder_vote_bound (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) (x : G) :
    3 * (badVotes f x (decoder f x)).card < Fintype.card G := by
  have hcount := vote_disagreement_le f x
  have hmajority : 9 * (Finset.univ.filter fun p : G × G =>
      vote f x p.1 ≠ vote f x p.2).card < 4 * (Fintype.card G)^2 := by omega
  exact BLRDecoder.majority_spec (vote f x) hmajority

theorem decoder_add (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) (x y : G) :
    decoder f (x + y) = decoder f x + decoder f y :=
  additive_of_badVotes_lt f (decoder f) (decoder_vote_bound f h) x y

/-- The decoder produces an additive homomorphism, with no commutativity assumption on G. -/
def decodedHom (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) : G →+ ZMod 2 where
  toFun := decoder f
  map_zero' := by
    have hz := decoder_add f h 0 0
    rw [zero_add] at hz
    have h' : decoder f 0 + 0 = decoder f 0 + decoder f 0 :=
      (add_zero _).trans hz
    exact (add_left_cancel h').symm
  map_add' := decoder_add f h

/-- The decoder's Hamming fraction is at most 3/2 times the rejection fraction. -/
theorem decodedHom_distance_bound (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) :
    2 * distance f (decodedHom f h) * Fintype.card G ≤ 3 * (badPairs f).card :=
  distance_bound f (decoder f) (decoder_vote_bound f h)

/-- The decoded homomorphism differs from the input on strictly fewer than a third
of the points. -/
theorem decodedHom_distance_lt (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) :
    3 * distance f (decodedHom f h) < Fintype.card G := by
  have hd := decodedHom_distance_bound f h
  by_contra! hn
  have hmul := Nat.mul_le_mul_right (Fintype.card G) hn
  rw [Nat.mul_assoc] at hmul hd
  rw [pow_two] at h
  omega

/-- Any homomorphism within one third of the input equals the majority decoder. -/
theorem decodedHom_unique (f : G → ZMod 2)
    (h : 9 * (badPairs f).card < 2 * (Fintype.card G)^2) (g : G →+ ZMod 2)
    (hg : 3 * distance f g < Fintype.card G) : g = decodedHom f h := by
  classical
  apply AddMonoidHom.ext
  intro x
  let E : Finset G := Finset.univ.filter fun y => f y ≠ g y
  let T := E.map (Equiv.addLeft x).symm.toEmbedding
  let W := badVotes f x (decoder f x)
  have hsmall : (E ∪ T ∪ W).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ]
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
    have hT : T.card = E.card := Finset.card_map _
    have hW : 3 * W.card < Fintype.card G := decoder_vote_bound f h x
    change 3 * E.card < Fintype.card G at hg
    omega
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  simp only [T, W, E, Finset.mem_union, Finset.mem_map_equiv, Equiv.symm_symm,
    Equiv.coe_addLeft, Finset.mem_filter, Finset.mem_univ, true_and, mem_badVotes,
    not_or, not_ne_iff] at hy
  obtain ⟨⟨hy, hxy⟩, hv⟩ := hy
  change g x = decoder f x
  rw [← hv, vote, hxy, hy, map_add, add_sub_cancel_right]

end BLR
