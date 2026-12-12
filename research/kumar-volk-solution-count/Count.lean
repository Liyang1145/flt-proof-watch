import CoordinateBridge
import LastRoot
import Product

set_option warningAsError true

namespace KumarVolk

open MvPolynomial
open scoped BigOperators

abbrev DerivativeSolution (k : ℕ) := {x : Fin (k + 2) → ℂ // Solution k x}

noncomputable instance rootFintype (k : ℕ) : Fintype (Root k) :=
  Fintype.subtype (Polynomial.nthRootsFinset (k + 1) (1 : ℂ))
    (fun _ => Polynomial.mem_nthRootsFinset k.succ_pos _)

theorem card_root (k : ℕ) : Fintype.card (Root k) = k + 1 := by
  exact (Fintype.subtype_card (Polynomial.nthRootsFinset (k + 1) (1 : ℂ))
    (fun _ => Polynomial.mem_nthRootsFinset k.succ_pos _)).trans
      (Complex.isPrimitiveRoot_exp (k + 1) k.succ_ne_zero).card_nthRootsFinset

noncomputable instance lastFintype {k : ℕ} (u : Prefix k) : Fintype (Last u) := by
  letI : Finite (Last u) := (pow_fiber_nonempty_finite (Nat.succ_pos (k + 1)) (fiberValue u)).2
  exact Fintype.ofFinite _

noncomputable instance solutionFintype (k : ℕ) : Fintype (DerivativeSolution k) :=
  Fintype.ofEquiv _ (solutionEquiv k).symm

theorem card_last {k : ℕ} (u : Prefix k) :
    Fintype.card (Last u) = if fiberValue u = 0 then 1 else k + 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact card_pow_fiber (Nat.succ_pos (k + 1)) (fiberValue u)

/-- Claim 3.1, with the complementary upper bound on distinct solutions. -/
theorem solution_card_bounds (k : ℕ) :
    (k + 1) ^ k ≤ Fintype.card (DerivativeSolution k) ∧
      Fintype.card (DerivativeSolution k) ≤ (k + 2) * (k + 1) ^ k := by
  rw [Fintype.card_congr (solutionEquiv k)]
  apply card_sigma_bounds Last (card_root k)
  · intro u
    exact (pow_fiber_nonempty_finite (Nat.succ_pos (k + 1)) (fiberValue u)).1
  · intro u
    rw [card_last]
    split <;> omega

/-- The zero right-hand sides give one distinct last-coordinate value each. -/
theorem solution_card_exact (k : ℕ) :
    Fintype.card (DerivativeSolution k) =
      let z := (Finset.univ.filter fun u : Prefix k => fiberValue u = 0).card
      z + (k + 2) * ((k + 1) ^ k - z) := by
  classical
  rw [Fintype.card_congr (solutionEquiv k)]
  exact card_sigma_exact Last fiberValue (card_root k)
    (fun u hu => by rw [card_last]; simp [hu])
    (fun u hu => by rw [card_last]; simp [hu])

end KumarVolk
