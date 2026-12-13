import AffineBase

namespace Affine25
open Finset

def reaches (B T : Finset P) : Prop :=
  ¬ (10 ∈ T ∨ 19 ∈ T ∨ 22 ∈ cols T) ∧
    (rect T (cols T) \ (rect ar ac ∪ rect B (cols B))).card = 52

instance (B T : Finset P) : Decidable (reaches B T) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem sharp7 : reaches {2,7} {12,14,17,18,21,23} := by decide +kernel
theorem sharp8 : reaches {2,8} {12,14,17,18,21,23} := by decide +kernel
theorem sharp9 : reaches {2,9} {12,14,17,18,21,23} := by decide +kernel
theorem sharp11 : reaches {2,11} {12,14,17,18,21,23} := by decide +kernel
theorem sharp14 : reaches {2,14} {11,12,16,18,22,23} := by decide +kernel
theorem sharp18 : reaches {2,18} {8,9,14,17,22,23} := by decide +kernel

#print axioms sharp7
#print axioms sharp18
end Affine25
