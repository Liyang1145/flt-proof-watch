import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin

/-! A three-bit parity example where both OR-of-CNFs bounds are tight.
Each clause forbids precisely one of the four odd words. -/
namespace CNFParity

def word (a b c : Bool) : Fin 3 → Bool :=
  fun i => if i = 0 then a else if i = 1 then b else c

def exclude (a b c : Bool) : Finset (Fin 3 × Bool) := {(0, !a), (1, !b), (2, !c)}

def S : Finset (Fin 3 → Bool) := {
  word false false false, word false true true, word true false true, word true true false}

def C : Finset (Finset (Finset (Fin 3 × Bool))) := {{
  exclude false false true, exclude false true false, exclude true false false, exclude true true true}}

theorem nonempty : S.Nonempty := ⟨word false false false, by decide⟩

theorem distance : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    2 ≤ (Finset.univ.filter (fun i : Fin 3 => x i ≠ y i)).card := by
  intro x hx y hy hne
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first | exact False.elim (hne rfl) | decide

private theorem exact_word (a b c : Bool) :
    (∃ A ∈ C, ∀ B ∈ A, ∃ l ∈ B, word a b c l.1 = l.2) ↔ word a b c ∈ S := by
  cases a <;> cases b <;> cases c <;> decide

theorem exactness : ∀ x : Fin 3 → Bool,
    (∃ A ∈ C, ∀ B ∈ A, ∃ l ∈ B, x l.1 = l.2) ↔ x ∈ S := by
  intro x
  have hx : x = word (x 0) (x 1) (x 2) := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rfl
  rw [hx]
  exact exact_word _ _ _

theorem sharp :
    let n := 3
    let k := 1
    let W := (C.biUnion id).filter (fun B => k < B.card)
    let w := ∑ B ∈ W, if B.card ≤ n then (B.card - k) * 2^(n-B.card) else 0
    S.card = 4 ∧ C.card = 1 ∧ W.card = 4 ∧ w = 8 ∧
      (∀ D : ℕ, D ≤ 1 → S.card * (n+k) * 2^D =
        k * C.card * 2^n + (S.card*k*D+w) * 2^D) ∧
      w = W.card * 2^(n-(k+1)) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro D hD
  have hd : D = 0 ∨ D = 1 := by omega
  rcases hd with rfl | rfl <;> decide

end CNFParity
