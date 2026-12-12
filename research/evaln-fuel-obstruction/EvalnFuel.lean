import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

set_option warningAsError true

namespace EvalnFuel

/-- A single fuel budget admitting every input from an injectively encoded finite
domain is at least the domain cardinality. This is a property of Mathlib's
numerical input guard, not a lower bound on the number of machine transitions. -/
theorem card_le_of_evaln (α : Type*) [Fintype α]
    (c : Nat.Partrec.Code) (enc : α → ℕ) (henc : Function.Injective enc)
    (fuel : ℕ) (h : ∀ a, ∃ out, Nat.Partrec.Code.evaln fuel c (enc a) = some out) :
    Fintype.card α ≤ fuel := by
  have hin : ∀ a, enc a < fuel := fun a => by
    obtain ⟨out, hout⟩ := h a
    exact Nat.Partrec.Code.evaln_bound (Option.mem_def.mpr hout)
  let e : α → Fin fuel := fun a => ⟨enc a, hin a⟩
  have ie : Function.Injective e := fun a b hab => henc (congrArg Fin.val hab)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e ie

/-- Even for an immediately halting simulation, success on all encoded binary
words of a fixed length forces an exponential uniform numerical fuel budget. -/
theorem binary_fuel_lower_bound (n fuel : ℕ)
    (c : Nat.Partrec.Code) (enc : (Fin n → Bool) → ℕ)
    (henc : Function.Injective enc)
    (h : ∀ a, ∃ out, Nat.Partrec.Code.evaln fuel c (enc a) = some out) :
    2 ^ n ≤ fuel := by
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using card_le_of_evaln (Fin n → Bool) c enc henc fuel h

end EvalnFuel
