import PairOR
import Mathlib.Algebra.BigOperators.Pi

namespace PairOR

private theorem unpack_nonzero {p d : ℕ} {E V : Type*} [Semiring E] [Fintype V]
    (e : E ≃+ (Fin d → ZMod p)) (a : V → E) (A : V → Bool) :
    (∑ x, (if A x = true then (1 : E) else 0) * a x) ≠ 0 ↔
    ∃ j, (∑ x, (if A x = true then (1 : ZMod p) else 0) * e (a x) j) ≠ 0 := by
  rw [← e.map_ne_zero_iff, Function.ne_iff, map_sum]
  refine exists_congr fun j => ?_
  rw [Finset.sum_apply, Pi.zero_apply]
  have h (x : V) : e ((if A x = true then (1 : E) else 0) * a x) j =
      (if A x = true then (1 : ZMod p) else 0) * e (a x) j := by
    cases A x <;> simp
  simp_rw [h]

/-- One scalar answer packs exactly `d` prime-field answers when the additive
coordinates are fixed. Only unrestricted linear rows are being considered. -/
theorem or_measurements_addEquiv_iff {p d : ℕ} [Fact p.Prime]
    {E : Type*} [Semiring E] (e : E ≃+ (Fin d → ZMod p))
    (q : ℕ) (V : Type*) [Fintype V] :
    (∃ a : Fin q → V → E, ∀ A : V → Bool,
      (∃ i, (∑ x, (if A x = true then (1 : E) else 0) * a i x) ≠ 0) ↔
        ∃ x, A x = true) ↔ Fintype.card V ≤ q * d * (p - 1) := by
  constructor
  · rintro ⟨a, ha⟩
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨A, hA, hz⟩ := exists_boolean_kernel (p := p) (q := q * d)
      (fun k x => e (a (finProdFinEquiv.symm k).1 x) (finProdFinEquiv.symm k).2) h
    obtain ⟨i, hi⟩ := (ha A).mpr hA
    obtain ⟨j, hj⟩ := (unpack_nonzero e _ A).mp hi
    exact hj (by simpa only [Equiv.symm_apply_apply] using hz (finProdFinEquiv (i, j)))
  · intro h
    obtain ⟨b, hb⟩ := exists_or_measurements (p := p) (q := q * d) h
    refine ⟨fun i x => e.symm (fun j => b (finProdFinEquiv (i, j)) x), fun A => ?_⟩
    rw [← hb A]
    simp_rw [unpack_nonzero e, AddEquiv.apply_symm_apply]
    constructor
    · rintro ⟨i, j, hj⟩
      exact ⟨finProdFinEquiv (i, j), hj⟩
    · rintro ⟨k, hk⟩
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact ⟨i, j, hk⟩

/-- Exact linear-measurement capacity for every finite extension of a prime field. -/
theorem or_measurements_extension_iff (p : ℕ) [Fact p.Prime]
    (E : Type*) [Field E] [Algebra (ZMod p) E] [Finite E]
    (q : ℕ) (V : Type*) [Fintype V] :
    (∃ a : Fin q → V → E, ∀ A : V → Bool,
      (∃ i, (∑ x, (if A x = true then (1 : E) else 0) * a i x) ≠ 0) ↔
        ∃ x, A x = true) ↔ Fintype.card V ≤ q * Module.finrank (ZMod p) E * (p - 1) := by
  let := Module.Finite.of_finite (R := ZMod p) (M := E)
  exact or_measurements_addEquiv_iff (Module.finBasis (ZMod p) E).equivFun.toAddEquiv q V

/-- Cardinality-only statement, requiring no supplied algebra structure. -/
theorem or_measurements_card_iff {p d : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] [Fintype E] (hE : Fintype.card E = p ^ d)
    (q : ℕ) (V : Type*) [Fintype V] :
    (∃ a : Fin q → V → E, ∀ A : V → Bool,
      (∃ i, (∑ x, (if A x = true then (1 : E) else 0) * a i x) ≠ 0) ↔
        ∃ x, A x = true) ↔ Fintype.card V ≤ q * d * (p - 1) := by
  have : CharP E p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    apply eq_zero_of_pow_eq_zero (n := d)
    rw [← Nat.cast_pow, ← hE, Nat.cast_card_eq_zero]
  let : Algebra (ZMod p) E := (ZMod.castHom (dvd_refl p) E).toAlgebra
  have hd : Module.finrank (ZMod p) E = d := by
    apply (Nat.pow_right_inj (Fact.out : p.Prime).one_lt).mp
    simpa only [ZMod.card, hE] using (Module.card_eq_pow_finrank (K := ZMod p) (V := E)).symm
  rw [or_measurements_extension_iff p E, hd]

end PairOR

