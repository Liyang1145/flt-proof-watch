import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! Exact-count definitions for three-query additive testing with Boolean outputs. -/

namespace BLR

variable {G : Type*} [AddGroup G] [Fintype G]

/-- The estimate at x obtained using the second input y. -/
def vote (f : G → ZMod 2) (x y : G) : ZMod 2 := f (x + y) - f y

/-- Ordered pairs on which the three-query test rejects. -/
def badPairs (f : G → ZMod 2) : Finset (G × G) :=
  Finset.univ.filter fun p => f (p.1 + p.2) ≠ f p.1 + f p.2

/-- The auxiliary inputs at which the vote differs from the proposed value. -/
def badVotes (f : G → ZMod 2) (x : G) (c : ZMod 2) : Finset G :=
  Finset.univ.filter fun y => vote f x y ≠ c

/-- Unnormalized Hamming distance. -/
def distance (f g : G → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x => f x ≠ g x).card

@[simp] theorem mem_badPairs (f : G → ZMod 2) (x y : G) :
    (x, y) ∈ badPairs f ↔ f (x + y) ≠ f x + f y := by simp [badPairs]

@[simp] theorem mem_badVotes (f : G → ZMod 2) (x y : G) (c : ZMod 2) :
    y ∈ badVotes f x c ↔ vote f x y ≠ c := by simp [badVotes]

end BLR
