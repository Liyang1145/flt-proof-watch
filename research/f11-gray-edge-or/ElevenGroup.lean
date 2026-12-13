import Init

/-! Consecutive blocks of five positions and the (possibly empty) final remainder. -/

namespace ElevenGroup

/-- The `i`-th position of complete block `j`. -/
def full (M : Nat) (j : Fin (M / 5)) (i : Fin 5) : Fin M :=
  ⟨5 * j.val + i.val, by omega⟩

/-- The `i`-th position of the remaining suffix. -/
def last (M : Nat) (i : Fin (M % 5)) : Fin M :=
  ⟨5 * (M / 5) + i.val, by omega⟩

@[simp] theorem full_val (M : Nat) (j : Fin (M / 5)) (i : Fin 5) :
    (full M j i).val = 5 * j.val + i.val := rfl

@[simp] theorem last_val (M : Nat) (i : Fin (M % 5)) :
    (last M i).val = 5 * (M / 5) + i.val := rfl

theorem full_succ_val (M : Nat) (j : Fin (M / 5)) (i : Fin 4) :
    (full M j i.succ).val = (full M j i.castSucc).val + 1 := rfl

/-- The quotient selects the block, and the remainder selects the position in it. -/
theorem cover (M : Nat) (x : Fin M) :
    (∃ j i, full M j i = x) ∨ (∃ i, last M i = x) := by
  by_cases h : x.val / 5 < M / 5
  · left
    refine ⟨⟨x.val / 5, h⟩, ⟨x.val % 5, by omega⟩, Fin.ext ?_⟩
    change 5 * (x.val / 5) + x.val % 5 = x.val
    omega
  · right
    refine ⟨⟨x.val % 5, by omega⟩, Fin.ext ?_⟩
    change 5 * (M / 5) + x.val % 5 = x.val
    omega

/-- Four queries per complete block and one per leftover position give ⌈8M/10⌉. -/
theorem budget (M : Nat) : 4 * (M / 5) + M % 5 = (8 * M + 9) / 10 := by
  omega

end ElevenGroup
