import Symmetry4

set_option autoImplicit false
open scoped BigOperators

namespace RandomOR4

def decodeTable : Table → (V3 → Bool) × (V3 → Bool) :=
  Prod.map RandomOR3.decodeTable RandomOR3.decodeTable

theorem decodeTable_bijective : Function.Bijective decodeTable :=
  RandomOR3.decodeTable_bijective.prodMap RandomOR3.decodeTable_bijective

def last (j : Fin 3) : ZMod 3 := j.val

private theorem last_bijective : Function.Bijective last := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by rw [Fintype.card_fin, ZMod.card]⟩
  intro a b h
  have h' := congrArg ZMod.val h
  simp only [last, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
  exact Fin.ext h'

def decodeQuery : Query → (Fin 3 → ZMod 3) × ZMod 3 :=
  Prod.map RandomOR3.decodeQuery last

theorem decodeQuery_bijective : Function.Bijective decodeQuery :=
  RandomOR3.decodeQuery_bijective.prodMap last_bijective

/-- Tensor-product interpolation, separating the final coordinate. -/
def eval (f : Table) (q : Query) : ZMod 3 :=
  (1 - last q.2) * RandomOR3.eval f.1 q.1 + last q.2 * RandomOR3.eval f.2 q.1

def countAt (f : Table) (q : Query) : Nat :=
  if q.2 = 0 then count3 f.1 q.1 else
    if q.2 = 1 then count3 f.2 q.1 else count3 f.1 q.1 + count3 f.2 q.1

theorem eval_factor (f : Table) (q : Query) :
    eval f q = (2 : ZMod 3) ^ (RandomOR3.dim q.1 + (if q.2 = 2 then 1 else 0)) *
      (countAt f q : ZMod 3) := by
  rcases f with ⟨a,b⟩
  rcases q with ⟨q,j⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j
  rcases hj with rfl | rfl | rfl
  · change (1 - 0) * RandomOR3.eval a q + 0 * RandomOR3.eval b q =
      2 ^ RandomOR3.dim q * (count3 a q : ZMod 3)
    simp [RandomOR3.eval_eq, count_equiv]
  · change (1 - 1) * RandomOR3.eval a q + 1 * RandomOR3.eval b q =
      2 ^ RandomOR3.dim q * (count3 b q : ZMod 3)
    simp [RandomOR3.eval_eq, count_equiv]
  · change (1 - 2) * RandomOR3.eval a q + 2 * RandomOR3.eval b q =
      2 ^ (RandomOR3.dim q + 1) * ((count3 a q + count3 b q : Nat) : ZMod 3)
    have ht : (1 : ZMod 3) - 2 = 2 := by decide
    simp only [ht, RandomOR3.eval_eq, count_equiv, Nat.cast_add, pow_succ]
    ring

theorem eval_zero (q : Query) : eval (0,0) q = 0 := by
  simp [eval, RandomOR3.eval_zero]

theorem hit_iff (f : Table) (q : Query) : hit f q = 1 ↔ eval f q ≠ 0 := by
  change detect (countAt f q) = 1 ↔ eval f q ≠ 0
  rw [eval_factor, mul_ne_zero_iff_left (pow_ne_zero _ (by decide : (2 : ZMod 3) ≠ 0))]
  rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  unfold detect
  split <;> simp_all

theorem hit_as_indicator (f : Table) (q : Query) :
    hit f q = if eval f q ≠ 0 then 1 else 0 := by
  by_cases h : eval f q ≠ 0
  · simpa [h] using (hit_iff f q).2 h
  · have hn : hit f q ≠ 1 := fun he => h ((hit_iff f q).1 he)
    change detect (countAt f q) ≠ 1 at hn
    change detect (countAt f q) = _
    unfold detect at *
    split <;> simp_all

end RandomOR4
