import EvalnFuel
import PleaNP.Barriers.BridgeSpec

set_option warningAsError true

namespace EvalnFuel

open PleaNP.Oracles PleaNP.Barriers.BridgeSpec Turing

/-- A bounded machine-to-code simulation must have sufficient numeric fuel on
any finite family of halting inputs on which its encoding is injective. -/
theorem card_le_of_bridge {Q : Type} {tm : FinTM2} [DecidableEq tm.Λ]
    {M : Machine Q tm} {ia : List (tm.Γ tm.k₀) → ℕ} {oa : Cfg Q tm → ℕ}
    (b : MachineCodeBridge M ia oa)
    (α : Type*) [Fintype α] (w : α → List (tm.Γ tm.k₀))
    (he : Function.Injective (ia ∘ w)) (fuel : ℕ)
    (h : ∀ x, ∃ cfg, HaltsWithin M (w x) fuel cfg) :
    Fintype.card α ≤ fuel := by
  refine card_le_of_evaln α b.code (ia ∘ w) he fuel ?_
  intro x
  obtain ⟨cfg, hcfg⟩ := h x
  exact ⟨oa cfg, b.simulates _ _ _ hcfg⟩

def haltTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Fin 2
  main := 0
  σ := PUnit
  initialState := PUnit.unit
  m := fun _ => TM2.Stmt.halt

private instance : DecidableEq haltTM.Λ := inferInstanceAs (DecidableEq (Fin 2))

/-- The query label is unreachable, since the program halts at the main label. -/
def haltMachine : Machine Unit haltTM where
  oracle := fun _ => false
  decode := fun _ => ()
  queryLabel := (1 : Fin 2)
  yesLabel := (1 : Fin 2)
  noLabel := (1 : Fin 2)

def haltCfg (w : List Bool) : Cfg Unit haltTM :=
  { cfg := { initList haltTM w with l := none }
    oracle := haltMachine.oracle }

/-- There is exactly one machine transition to a halted configuration, and it
does not ask an oracle question. -/
theorem haltMachine_halts (w : List Bool) : HaltsWithin haltMachine w 1 (haltCfg w) := by
  exact ⟨⟨⟨⟨1, rfl⟩, Nat.le_refl 1⟩⟩, rfl⟩

/-- For an oracle-free one-step machine, the unchanged same-fuel bridge fails
even with any injective input encoding and any output decoding. Two one-bit
inputs already exceed the single available natural below fuel 1. -/
theorem not_same_fuel_bridge (ia : List Bool → ℕ) (he : Function.Injective ia)
    (oa : Cfg Unit haltTM → ℕ) : ¬ BridgeStatement haltMachine ia oa := by
  rintro ⟨b⟩
  have h := card_le_of_bridge b Bool (fun x => [x])
    (by
      intro x y h
      change ia [x] = ia [y] at h
      simpa using he h)
    1 (fun x => ⟨haltCfg [x], haltMachine_halts [x]⟩)
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (Fintype.card_bool ▸ h)

end EvalnFuel
