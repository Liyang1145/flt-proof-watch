import BridgeFuel
import PleaNP.Barriers.DiagonalUB

set_option warningAsError true

namespace PleaNP.Barriers.BGSDiagonal

open PleaNP.Oracles PleaNP.Barriers.BridgeSpec Turing

/-- Both answers route the existing U_B verifier to a halted configuration
in two machine transitions, without assuming an effective oracle. -/
theorem ubM_halts_two (B : Oracle Query) (w : List Bool) :
    HaltsWithin (ubM B) w 2 (ubRun B w) := by
  refine ⟨⟨⟨⟨2, ?_⟩, Nat.le_refl 2⟩⟩, ?_⟩
  · cases h : B (decodeWord w) <;>
      simp [ubRun, flip, Option.bind_eq_bind, step, initCfg, initList, ubM, ubTM, h] <;>
      congr 1
  · cases h : B (decodeWord w) <;>
      simp [ubRun, step, initCfg, initList, ubM, ubTM, h]

/-- The obstruction holds on *actual certificate inputs* of the U_B verifier.
For n = 2 the four valid words `ubEa 2 (encodeList 2 x)` have length five,
but the verifier halts within two steps on each. No claim about the time
complexity of deciding the unary language U_B is made. -/
theorem not_bridgeStatement_ubM (B : Oracle Query) {ia : List Bool → ℕ}
    (hinj : Function.Injective ia) (oa : Cfg Query ubTM → ℕ) :
    ¬ BridgeStatement (ubM B) ia oa := by
  rintro ⟨b⟩
  let word : Bits 2 → List Bool := fun x => ubEa 2 (encodeList 2 x)
  have hword : Function.Injective word := by
    intro x y hxy
    have hd := congrArg decodeWord hxy
    dsimp only [word] at hd
    rw [decode_ea_encode, decode_ea_encode] at hd
    exact sigma_mk_injective hd
  have hhalt (x : Bits 2) : ∃ cfg, HaltsWithin (ubM B) (word x) 2 cfg :=
    ⟨_, ubM_halts_two B (word x)⟩
  have hb := EvalnFuel.card_le_of_bridge b (Bits 2) word (hinj.comp hword) 2 hhalt
  simp only [Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hb
  exact (by decide : ¬ (2 : ℕ) ^ 2 ≤ 2) hb


end PleaNP.Barriers.BGSDiagonal
