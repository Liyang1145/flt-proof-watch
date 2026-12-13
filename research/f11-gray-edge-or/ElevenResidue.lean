import Mathlib.Data.ZMod.Basic

/-! The two nonzero orbits of multiplication by 4 modulo 11 contain 9 and 10,
respectively. Thus neither can be a whole block of five counts from 0 to 8. -/

namespace ElevenResidue

/-- The only finite check is the eleven choices for the initial residue. -/
private theorem orbit :
    ∀ a : ZMod 11, (∀ i : Fin 5, ((4 : ZMod 11) ^ i.val * a).val ≤ 8) → a = 0 := by
  decide

/-- Four homogeneous edge tests force all five bounded residues to vanish. -/
theorem block (c : Fin 5 → ZMod 11) (h : ∀ i, (c i).val ≤ 8)
    (step : ∀ i : Fin 4, c i.succ = 4 * c i.castSucc) : ∀ i, c i = 0 := by
  have hp : ∀ i : Fin 5, c i = 4 ^ i.val * c 0 := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ j ih => rw [step j, ih, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_assoc]
  have hz : c 0 = 0 := orbit (c 0) fun i => by rw [← hp i]; exact h i
  intro i
  rw [hp i, hz, mul_zero]

/-- A small natural count embeds as its own least representative. -/
theorem count_val {n : ℕ} (hn : n ≤ 8) : (n : ZMod 11).val = n :=
  ZMod.val_natCast_of_lt (by omega)

/-- Natural-count version of the five-residue obstruction. -/
theorem counts (c : Fin 5 → ℕ) (h : ∀ i, c i ≤ 8)
    (step : ∀ i : Fin 4, (c i.succ : ZMod 11) = 4 * (c i.castSucc : ZMod 11)) :
    ∀ i, c i = 0 := by
  have hz := block (fun i => (c i : ZMod 11))
    (fun i => by rw [count_val (h i)]; exact h i) step
  intro i
  rw [← count_val (h i), hz i, ZMod.val_zero]

end ElevenResidue
