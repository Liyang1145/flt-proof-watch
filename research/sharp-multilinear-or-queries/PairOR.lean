import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-- Midpoint of the edge whose final coordinates are fixed by `s`. -/
private def pairQuery {F : Type} [Field F] {m : ℕ} (s : Fin m → Bool) : Fin (m + 1) → F :=
  Fin.cases (1 / 2 : F) (fun i => if s i = true then 1 else 0)

/-- Only the two endpoints of the edge contribute, with equal weights. -/
private theorem pair_mle {F : Type} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    (s : Fin m → Bool) (A : (Fin (m + 1) → Bool) → Bool) :
    (∑ x : Fin (m + 1) → Bool, (if A x = true then (1 : F) else 0) *
      ∏ i : Fin (m + 1), (if x i = true then pairQuery s i else 1 - pairQuery s i)) =
      ((if A (Fin.cases false s) = true then (1 : F) else 0) +
       (if A (Fin.cases true s) = true then (1 : F) else 0)) / 2 := by
  let edge : Bool → Fin (m + 1) → Bool := fun b => Fin.cases b s
  have hne : edge false ≠ edge true := fun h => Bool.false_ne_true (congrFun h 0)
  have hw (b : Bool) : (∏ i : Fin (m + 1),
      if edge b i = true then pairQuery s i else 1 - pairQuery s i) = (1 / 2 : F) := by
    rw [Fin.prod_univ_succ, Finset.prod_eq_one, mul_one]
    · let : NeZero (2 : F) := ⟨h2⟩
      cases b
      · exact sub_half (1 : F)
      · rfl
    · intro i _
      cases hs : s i <;> simp [edge, pairQuery, hs]
  rw [← Finset.sum_subset (Finset.subset_univ {edge false, edge true}), Finset.sum_pair hne,
    hw, hw, mul_one_div, mul_one_div, ← add_div]
  -- Any other vertex disagrees with the suffix at a coordinate of weight zero.
  intro x _ hx
  have hne' : x ≠ edge (x 0) := by
    intro h
    apply hx
    rw [h]
    cases x 0 <;> simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne'
  apply mul_eq_zero_of_right
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    change x i.succ ≠ s i at hi
    simp only [pairQuery, Fin.cases_succ]
    revert hi
    cases x i.succ <;> cases s i <;> simp



namespace PairExist

theorem flag_sum_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a b : Bool) :
    (((if a = true then (1 : K) else 0) + (if b = true then 1 else 0)) / 2) ≠ 0 ↔
      a = true ∨ b = true := by
  cases a <;> cases b <;> simp [h2, one_add_one_eq_two]

theorem cover {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {m : ℕ}
    (Q : (Fin m → Bool) → Fin (m+1) → K)
    (measure : (Fin (m+1) → K) → ((Fin (m+1) → Bool) → Bool) → K)
    (hmeasure : ∀ s A, measure (Q s) A =
      ((if A (Fin.cases false s) = true then (1 : K) else 0) +
       (if A (Fin.cases true s) = true then 1 else 0)) / 2) :
    ∃ q : Fin (2^m) → Fin (m+1) → K, ∀ A,
      (∃ t, measure (q t) A ≠ 0) ↔ ∃ x, A x = true := by
  classical
  let e : (Fin m → Bool) ≃ Fin (2^m) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun t => Q (e.symm t), fun A => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    rw [hmeasure, flag_sum_ne_zero h2] at ht
    exact ht.elim (fun h => ⟨Fin.cases false (e.symm t), h⟩)
      (fun h => ⟨Fin.cases true (e.symm t), h⟩)
  · rintro ⟨x, hx⟩
    let s : Fin m → Bool := fun i => x i.succ
    have he : Fin.cases (x 0) s = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [s]
    refine ⟨e s, ?_⟩
    change measure (Q (e.symm (e s))) A ≠ 0
    rw [Equiv.symm_apply_apply, hmeasure, flag_sum_ne_zero h2]
    rw [← he] at hx
    cases h : x 0
    · exact Or.inl (by simpa [h] using hx)
    · exact Or.inr (by simpa [h] using hx)

theorem two_ne_zero_of_three_eq_zero {K : Type} [Field K] (h3 : (3 : K) = 0) :
    (2 : K) ≠ 0 := by
  intro h2
  have h : (2 : K) + 1 = 0 := by simpa only [show (2 : K) + 1 = 3 by norm_num] using h3
  rw [h2, zero_add] at h
  exact one_ne_zero h

end PairExist


namespace PairOR

open MvPolynomial

/-- Over the prime field, fewer than `|V| / (p - 1)` linear measurements
miss a nonzero Boolean vector.  Substitute one Fermat power per coordinate
and apply Chevalley–Warning to the resulting polynomial system. -/
theorem exists_boolean_kernel {p q : ℕ} [Fact p.Prime] {V : Type*} [Fintype V]
    (a : Fin q → V → ZMod p) (h : q * (p - 1) < Fintype.card V) :
    ∃ A : V → Bool, (∃ x, A x = true) ∧
      ∀ i, (∑ x, (if A x = true then (1 : ZMod p) else 0) * a i x) = 0 := by
  classical
  let f : Fin q → MvPolynomial V (ZMod p) :=
    fun i => ∑ x, X x ^ (p - 1) * C (a i x)
  have hd (i : Fin q) : (f i).totalDegree ≤ p - 1 := by
    apply totalDegree_finsetSum_le
    intro x _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X_pow, totalDegree_C, Nat.add_zero]
  have hs : (∑ i, (f i).totalDegree) < Fintype.card V := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hd i) ?_
    simpa using h
  let S := { y : V → ZMod p // ∀ i, eval y (f i) = 0 }
  have hdiv : p ∣ Fintype.card S := by
    convert! char_dvd_card_solutions_of_fintype_sum_lt p hs using 2
  let z : S := ⟨0, by intro i; simp [f, ZMod.pow_card_sub_one]⟩
  have : Nonempty S := ⟨z⟩
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp
    ((Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd Fintype.card_pos hdiv))
  obtain ⟨y, hy⟩ := exists_ne z
  have hy0 : y.val ≠ 0 := fun he => hy (Subtype.ext he)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hy0
  refine ⟨fun v => decide (y.val v ≠ 0), ⟨x, decide_eq_true hx⟩, ?_⟩
  intro i
  simpa only [f, eval_sum, map_mul, map_pow, eval_X, eval_C,
    ZMod.pow_card_sub_one, decide_eq_true_eq] using y.property i

end PairOR



namespace PairOR

/-- Even allowing arbitrary points, every list of prime-field multilinear
evaluations that detects every nonempty support has this many rows. -/
theorem multilinear_lower_bound {p q n : ℕ} [Fact p.Prime]
    (z : Fin q → Fin n → ZMod p)
    (hd : ∀ A : (Fin n → Bool) → Bool, (∃ x, A x = true) →
      ∃ t, (∑ x : Fin n → Bool, (if A x = true then (1 : ZMod p) else 0) *
        ∏ i : Fin n, (if x i = true then z t i else 1 - z t i)) ≠ 0) :
    2 ^ n ≤ q * (p - 1) := by
  apply Nat.le_of_not_gt
  intro h
  let a (t : Fin q) (x : Fin n → Bool) : ZMod p :=
    ∏ i : Fin n, (if x i = true then z t i else 1 - z t i)
  obtain ⟨A, ha, hk⟩ := exists_boolean_kernel a (by simpa [Fintype.card_fun] using h)
  obtain ⟨t, ht⟩ := hd A ha
  exact ht (hk t)

/-- The pair count is necessary over the three-element field. -/
theorem pair_count_lower_bound {q n : ℕ} (hn : 1 ≤ n) (z : Fin q → Fin n → ZMod 3)
    (hd : ∀ A : (Fin n → Bool) → Bool,
      (∃ t, (∑ x : Fin n → Bool, (if A x = true then (1 : ZMod 3) else 0) *
        ∏ i : Fin n, (if x i = true then z t i else 1 - z t i)) ≠ 0) ↔
      (∃ x, A x = true)) : 2 ^ (n - 1) ≤ q := by
  have h := multilinear_lower_bound z fun A => (hd A).mpr
  rw [← Nat.sub_add_cancel hn, pow_succ] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

end PairOR



namespace PairOR

/-- Partition the input indices into blocks of at most `p - 1` bits.  Each linear
measurement counts the accepted bits in one block; positive counts cannot vanish
modulo `p`.  The construction also covers the empty input and zero measurements. -/
theorem exists_or_measurements {p q : ℕ} [Fact p.Prime] {V : Type*} [Fintype V]
    (h : Fintype.card V ≤ q * (p - 1)) :
    ∃ a : Fin q → V → ZMod p, ∀ A : V → Bool,
      (∃ i, (∑ x, (if A x = true then (1 : ZMod p) else 0) * a i x) ≠ 0) ↔
        ∃ x, A x = true := by
  let e : V ↪ Fin q × Fin (p - 1) :=
    ((Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb h)).trans
      finProdFinEquiv.symm.toEmbedding
  refine ⟨fun i x => if (e x).1 = i then 1 else 0, fun A => ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    by_contra! hn
    simp [hn] at hi
  · rintro ⟨x, hx⟩
    refine ⟨(e x).1, ?_⟩
    let T := Finset.univ.filter fun y => A y = true ∧ (e y).1 = (e x).1
    have hpos : 0 < T.card := Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, rfl⟩⟩
    have hle : T.card ≤ (Finset.univ : Finset (Fin (p - 1))).card := by
      refine Finset.card_le_card_of_injOn (fun y => (e y).2) (fun _ _ => Finset.mem_univ _) ?_
      intro y hy z hz hyz
      exact e.injective (Prod.ext
        ((Finset.mem_filter.mp hy).2.2.trans (Finset.mem_filter.mp hz).2.2.symm) hyz)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hlt := Nat.lt_of_le_sub_one (Fact.out : p.Prime).pos hle
    simp only [ite_zero_mul, one_mul, ← ite_and, Finset.sum_boole,
      Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hpos hlt

end PairOR


namespace PairOR

def interpolate {K : Type} [Field K] {n : ℕ} (q : Fin n → K)
    (A : (Fin n → Bool) → Bool) : K :=
  ∑ x : Fin n → Bool, (if A x = true then (1 : K) else 0) *
    ∏ i : Fin n, if x i = true then q i else 1 - q i

/-- An edge midpoint per suffix detects OR over any field in which 2 is nonzero. -/
theorem edge_queries {K : Type} [Field K] (n : ℕ) (h2 : (2 : K) ≠ 0) (hn : 1 ≤ n) :
    ∃ q : Fin (2^(n-1)) → Fin n → K, ∀ A : (Fin n → Bool) → Bool,
      (∃ t, interpolate (q t) A ≠ 0) ↔ ∃ x, A x = true := by
  cases n with
  | zero => omega
  | succ m =>
    simpa only [Nat.succ_sub_one] using
      (PairExist.cover h2 (m := m) pairQuery interpolate
        (fun s A => pair_mle h2 s A))

theorem three_edge_queries (K : Type) [Field K] (n : ℕ) (h3 : (3 : K) = 0) (hn : 1 ≤ n) :
    ∃ q : Fin (2^(n-1)) → Fin n → K, ∀ A : (Fin n → Bool) → Bool,
      (∃ t, interpolate (q t) A ≠ 0) ↔ ∃ x, A x = true :=
  edge_queries n (PairExist.two_ne_zero_of_three_eq_zero h3) hn

/-- Exact existence threshold for unrestricted linear forms over a prime field. -/
theorem prime_linear_iff {p q : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] :
    (∃ a : Fin q → V → ZMod p, ∀ A : V → Bool,
      (∃ i, (∑ x, (if A x = true then (1 : ZMod p) else 0) * a i x) ≠ 0) ↔
        ∃ x, A x = true) ↔ Fintype.card V ≤ q * (p - 1) := by
  refine ⟨?_, exists_or_measurements⟩
  rintro ⟨a, ha⟩
  by_contra hn
  obtain ⟨A, hA, hz⟩ := exists_boolean_kernel a (Nat.lt_of_not_ge hn)
  obtain ⟨i, hi⟩ := (ha A).mpr hA
  exact hi (hz i)

/-- The optimum for true evaluation queries over the three-element field. -/
theorem three_evaluation_optimum (n q : ℕ) (hn : 1 ≤ n) :
    (∃ z : Fin q → Fin n → ZMod 3, ∀ A : (Fin n → Bool) → Bool,
      (∃ t, interpolate (z t) A ≠ 0) ↔ ∃ x, A x = true) ↔ 2^(n-1) ≤ q := by
  constructor
  · rintro ⟨z, hz⟩
    exact pair_count_lower_bound hn z hz
  · intro h
    obtain ⟨z, hz⟩ := three_edge_queries (ZMod 3) n (by decide) hn
    let e : Fin (2^(n-1)) ↪ Fin q := Fin.castLEEmb h
    refine ⟨fun i => if hi : ∃ j, e j = i then z (Classical.choose hi) else 0, ?_⟩
    intro A
    constructor
    · rintro ⟨t, ht⟩
      by_contra! ha
      simp [interpolate, ha] at ht
    · intro hA
      obtain ⟨t, ht⟩ := (hz A).mpr hA
      refine ⟨e t, ?_⟩
      simp [ht]

end PairOR
