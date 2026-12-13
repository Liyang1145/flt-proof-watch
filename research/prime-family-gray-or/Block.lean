import Mathlib.Tactic.Ring

/-! Quotient and remainder accounting for arbitrary complete block size. -/
namespace GrayBlock

/-- The i-th position of a complete block. Its length is s+1. -/
def full (s M : ℕ) (j : Fin (M/(s+1))) (i : Fin (s+1)) : Fin M :=
  ⟨(s+1)*j.val + i.val, by
    calc
      _ < (s+1)*j.val + (s+1) := Nat.add_lt_add_left i.isLt _
      _ = (s+1)*(j.val+1) := by rw [Nat.mul_succ]
      _ ≤ (s+1)*(M/(s+1)) := Nat.mul_le_mul_left _ j.isLt
      _ ≤ M := Nat.mul_div_le _ _⟩

/-- The i-th position after the complete blocks. -/
def last (s M : ℕ) (i : Fin (M%(s+1))) : Fin M :=
  ⟨(s+1)*(M/(s+1))+i.val, by
    have h := Nat.mod_add_div M (s+1)
    have hl := i.isLt
    omega⟩

theorem full_succ_val (s M : ℕ) (j : Fin (M/(s+1))) (i : Fin s) :
    (full s M j i.succ).val = (full s M j i.castSucc).val+1 := by
  change (s+1)*j.val+(i.val+1) = ((s+1)*j.val+i.val)+1
  omega

/-- Every position is in a complete block or in the remaining suffix. -/
theorem cover (s M : ℕ) (x : Fin M) :
    (∃ j i, full s M j i=x) ∨ (∃ i, last s M i=x) := by
  let L := s+1
  have hL : 0<L := Nat.succ_pos _
  have hx := x.isLt
  have hxD := Nat.mod_add_div x.val L
  have hMD := Nat.mod_add_div M L
  by_cases hg : x.val/L < M/L
  · left
    exact ⟨⟨x.val/L,hg⟩,⟨x.val%L,Nat.mod_lt _ hL⟩, Fin.ext (by
      change L*(x.val/L)+x.val%L=x.val
      omega)⟩
  · have hq : x.val/L=M/L := le_antisymm (Nat.div_le_div_right hx.le) (by omega)
    rw [hq] at hxD
    right
    refine ⟨⟨x.val%L, ?_⟩,Fin.ext ?_⟩
    · change x.val%L<M%L
      omega
    · change L*(M/L)+x.val%L=x.val
      omega

/-- A full block spends s queries on s+1 positions; a remaining position costs one. -/
def budget (s M : ℕ) := s*(M/(s+1))+M%(s+1)

theorem budget_mul (s M : ℕ) :
    budget s M*(s+1) = s*M+M%(s+1) := by
  let L := s+1
  have h := Nat.mod_add_div M L
  change (s*(M/L)+M%L)*L=s*M+M%L
  calc
    _ = s*(M%L+L*(M/L))+M%L := by dsimp [L]; ring
    _ = _ := by rw [h]

theorem budget_le_iff (s M q : ℕ) :
    budget s M≤q ↔ s*M≤q*(s+1) := by
  have h := budget_mul s M
  have hr : M%(s+1)<s+1 := Nat.mod_lt M (by omega)
  constructor
  · intro hq
    have hm := Nat.mul_le_mul_right (s+1) hq
    omega
  · intro hq
    by_contra! hn
    have hm := Nat.mul_le_mul_right (s+1) (Nat.succ_le_of_lt hn)
    rw [Nat.succ_mul] at hm
    omega

end GrayBlock
