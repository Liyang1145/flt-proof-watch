import ElevenOR

namespace ElevenOR
open PairOR

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem seven_optimum (q : ℕ) :
    (∃ T : Tree (ZMod 11) (Fin 7 → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 13 ≤ q := by
  simpa [cost] using adaptive_iff 7 q

theorem six_optimum (q : ℕ) :
    (∃ T : Tree (ZMod 11) (Fin 6 → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 7 ≤ q := by
  simpa [cost] using adaptive_iff 6 q

theorem zero_optimum (q : ℕ) :
    (∃ T : Tree (ZMod 11) (Fin 0 → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 1 ≤ q := by
  simpa [cost] using adaptive_iff 0 q

end ElevenOR
