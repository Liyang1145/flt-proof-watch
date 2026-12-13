import PairOR
import PairExtension
import AdaptiveExtension
import Mathlib.FieldTheory.Finite.Basic


namespace PairOR

/-- A field of order nine has characteristic three and a square root of minus one. -/
theorem nine_root {E : Type*} [Field E] [Fintype E] (hE : Fintype.card E = 9) :
    (3 : E) = 0 ∧ ∃ u : E, u ^ 2 = -1 := by
  have h3 : ((3 : ℕ) : E) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [← Nat.cast_pow, show (3 : ℕ) ^ 2 = 9 by decide, ← hE, Nat.cast_card_eq_zero]
  have : CharP E 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr h3
  have h2 : ringChar E ≠ 2 := by rw [ringChar.eq E 3]; decide
  have hs : IsSquare (-1 : E) := by
    apply (FiniteField.isSquare_iff h2 (neg_ne_zero.mpr one_ne_zero)).mpr
    exact Even.neg_one_pow (by rw [hE]; exact ⟨2, rfl⟩ : Even (Fintype.card E / 2))
  obtain ⟨u, hu⟩ := hs.exists_sq
  exact ⟨by simpa only [Nat.cast_ofNat] using h3, u, hu.symm⟩

end PairOR

namespace PairOR

/-- A family of genuine evaluation points detecting every nonempty Boolean support. -/
def HasMLEDetector (K : Type*) [Field K] (n q : ℕ) : Prop :=
  ∃ z : Fin q → Fin n → K, ∀ A : (Fin n → Bool) → Bool,
    (∃ t, (∑ x, (if A x = true then (1 : K) else 0) *
      (∏ i, if x i = true then z t i else 1 - z t i)) ≠ 0) ↔ ∃ x, A x = true

variable {K : Type*} [Field K] {n q : ℕ}

/-- Fix one coordinate of a query at a Boolean endpoint to isolate the corresponding slice. -/
theorem slice_mle (b : Bool) (z : Fin n → K) (A : (Fin (n+1) → Bool) → Bool) :
    (∑ x, (if A x = true then (1 : K) else 0) *
      (∏ i, if x i = true then Fin.cons (α := fun _ => K) (if b then (1 : K) else 0) z i
        else 1 - Fin.cons (α := fun _ => K) (if b then (1 : K) else 0) z i)) =
    (∑ x : Fin n → Bool, (if A (Fin.cons b x) = true then (1 : K) else 0) *
      (∏ i, if x i = true then z i else 1 - z i)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
  rw [← e.sum_comp (fun x => (if A x = true then (1 : K) else 0) *
    (∏ i, if x i = true then Fin.cons (α := fun _ => K) (if b then (1 : K) else 0) z i
      else 1 - Fin.cons (α := fun _ => K) (if b then (1 : K) else 0) z i))]
  cases b <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Fin.consEquiv_apply,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ite_true, ite_false,
      sub_zero, sub_self, zero_mul, one_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add] <;> rfl

/-- Lift a detector to one more bit by querying both slices independently. -/
theorem HasMLEDetector.succ (h : HasMLEDetector K n q) :
    HasMLEDetector K (n+1) (q*2) := by
  obtain ⟨z, hz⟩ := h
  let e : (Fin q × Bool) ≃ Fin (q*2) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun t => Fin.cons (if (e.symm t).2 then 1 else 0) (z (e.symm t).1), fun A => ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    simp only [slice_mle] at ht
    obtain ⟨x, hx⟩ := (hz (fun x => A (Fin.cons (e.symm t).2 x))).mp ⟨(e.symm t).1, ht⟩
    exact ⟨_, hx⟩
  · rintro ⟨x, hx⟩
    have hs : A (Fin.cons (x 0) (Fin.tail x)) = true := by rw [Fin.cons_self_tail, hx]
    obtain ⟨t, ht⟩ := (hz (fun y => A (Fin.cons (x 0) y))).mpr ⟨Fin.tail x, hs⟩
    refine ⟨e (t, x 0), ?_⟩
    simp only [Equiv.symm_apply_apply, slice_mle]
    exact ht

/-- A detector on n coordinates gives q·2^m probes on n+m coordinates. -/
theorem HasMLEDetector.lift (h : HasMLEDetector K n q) (m : ℕ) :
    HasMLEDetector K (n+m) (q * 2^m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact ih.succ

end PairOR

namespace PairOR

theorem quadratic_queries {K : Type} [Field K] (h3 : (3 : K) = 0) (u : K)
    (hu : u^2 = -1) {n : ℕ} (hn : 2 ≤ n) :
    HasMLEDetector K n (2^(n-2)) := by
  have h : HasMLEDetector K 2 1 := by
    refine ⟨fun _ _ => u, fun A => ⟨?_, ?_⟩⟩
    · rintro ⟨_, hA⟩
      exact (PairExtension.quadratic_single_query h3 u hu A).mp hA
    · intro hA
      exact ⟨0, (PairExtension.quadratic_single_query h3 u hu A).mpr hA⟩
  have H := h.lift (n-2)
  rwa [Nat.add_comm 2 (n-2), Nat.sub_add_cancel hn, one_mul] at H

theorem nine_mle_iff_of_root {K : Type} [Field K] [Fintype K] (hK : Fintype.card K = 9)
    (u : K) (hu : u^2 = -1) {n q : ℕ} (hn : 2 ≤ n) :
    (∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 2^(n-2) ≤ q := by
  have h3 : (3 : K) = 0 := (nine_root hK).1
  constructor
  · rintro ⟨T, hc, _, hq⟩
    exact (T.nine_card_path_bound hK hn hc).trans (hq _)
  · intro hq
    obtain ⟨z, hz⟩ := quadratic_queries h3 u hu hn
    exact Tree.of_mle z hq hz

end PairOR

namespace PairOR

/-- Two free Boolean coordinates per query are optimal over any nine-element field. -/
theorem nine_mle_iff {K : Type} [Field K] [Fintype K] (hK : Fintype.card K = 9)
    {n q : ℕ} (hn : 2 ≤ n) :
    (∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 2^(n-2) ≤ q := by
  obtain ⟨_, u, hu⟩ := nine_root hK
  exact nine_mle_iff_of_root hK u hu hn

end PairOR
