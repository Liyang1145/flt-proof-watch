import FiniteRankTools
import AdaptiveExtension

namespace RankGreedy

open RankLinear

theorem separating_queries {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra F K] {n d q : ℕ}
    (hcard : Fintype.card K = Fintype.card F ^ d) (hq : 2 ^ n ≤ q * d) :
    ∃ z : Fin q → Fin n → K, ∀ x : Table F n, (∀ i, eval (z i) x = 0) → x = 0 := by
  classical
  let L : (Fin n → K) → Table F n →ₗ[F] K := eval
  have hU (U : Submodule F (Table F n)) (hr : Module.finrank F U ≤ d) :
      ∃ z, Function.Injective (L z ∘ U.subtype) :=
    subspace_separating_of_avoid hcard RankAvoid.exists_point U hr
  have hbudget : Module.finrank F (Table F n) ≤ q*d := (finrank_table F n).symm ▸ hq
  exact exists_queries_of_rank_drop L d q (exists_query_rank_drop L d hU) hbudget

end RankGreedy




namespace RankGreedy

open RankLinear

/-- For arbitrary base-field tables, the rank budget is necessary and sufficient.
This is an exact recovery statement, not the weaker Boolean OR objective. -/
theorem separating_queries_iff {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra F K] {n d q : ℕ}
    (hcard : Fintype.card K = Fintype.card F ^ d) :
    (∃ z : Fin q → Fin n → K, ∀ x : Table F n, (∀ i, eval (z i) x = 0) → x = 0) ↔
      2 ^ n ≤ q * d := by
  refine ⟨fun h => ?_, separating_queries hcard⟩
  have hd : Module.finrank F K = d :=
    (Nat.pow_right_inj Fintype.one_lt_card).mp
      ((Module.card_eq_pow_finrank (K := F) (V := K)).symm.trans hcard)
  have hr := rank_budget_of_queries (eval (F := F) (K := K) (n := n)) q h
  rwa [finrank_table, hd] at hr

/-- `q` extension-field evaluations can distinguish all base-field tables exactly
when they supply at least as many base-field coordinates as there are entries. -/
theorem recovery_iff_budget {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra F K] {n d q : ℕ}
    (hcard : Fintype.card K = Fintype.card F ^ d) :
    (∃ z : Fin q → Fin n → K, Function.Injective (fun x : Table F n => fun i => eval (z i) x)) ↔
      2 ^ n ≤ q * d := by
  rw [← separating_queries_iff hcard (n := n) (q := q)]
  apply exists_congr
  intro z
  let A : Table F n →ₗ[F] (Fin q → K) := LinearMap.pi (fun i => eval (z i))
  change Function.Injective A ↔ _
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  simp only [A, funext_iff, LinearMap.pi_apply, Pi.zero_apply]

end RankGreedy


/-!
# Packing a dyadic block of bits into a prime-field coefficient

Prepend `k` midpoint coordinates to a query.  Its value is the extension of
the table of block counts, scaled by `(1 / 2) ^ k`.  Counts below the
characteristic vanish in the field exactly when the block is empty.
-/

namespace RankBlock

open PairOR RankLinear

variable {n : ℕ}

private def slice (A : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : Fin n → Bool) : Bool :=
  A (Fin.cons b s)

/-- Number of accepting prefixes of length `k` for a given suffix. -/
def count : (k : ℕ) → ((Fin (n + k) → Bool) → Bool) → (Fin n → Bool) → ℕ
  | 0, A, s => if A s then 1 else 0
  | k + 1, A, s => count k (slice A false) s + count k (slice A true) s

theorem count_le (k : ℕ) (A : (Fin (n + k) → Bool) → Bool) (s : Fin n → Bool) :
    count k A s ≤ 2 ^ k := by
  induction k with
  | zero => simp only [count, pow_zero]; split <;> decide
  | succ k ih =>
    rw [count, pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

private theorem all_zero_iff (k : ℕ) (A : (Fin (n + k) → Bool) → Bool) :
    (∀ s : Fin n → Bool, count k A s = 0) ↔ ∀ x, A x ≠ true := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    simp only [count, Nat.add_eq_zero_iff, forall_and, ih]
    change _ ↔ ∀ x : Fin (n + k + 1) → Bool, A x ≠ true
    rw [Fin.forall_fin_succ_pi, Bool.forall_bool]
    rfl

/-- Reduction modulo `p` preserves nonemptiness when the block width is below `p`. -/
theorem pack_ne_zero_iff {p k : ℕ} (hkp : 2 ^ k < p)
    (A : (Fin (n + k) → Bool) → Bool) :
    (fun s : Fin n → Bool => (count k A s : ZMod p)) ≠ 0 ↔ ∃ x, A x = true := by
  have h (s : Fin n → Bool) : (count k A s : ZMod p) = 0 ↔ count k A s = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd => Nat.eq_zero_of_not_pos (fun hpos =>
      (lt_of_le_of_lt (count_le k A s) hkp).not_ge (Nat.le_of_dvd hpos hd)),
      fun he => he ▸ dvd_zero _⟩
  rw [Ne, funext_iff]
  simp only [Pi.zero_apply, h, all_zero_iff, not_forall, not_not]

variable {K : Type} [Field K]

/-- Prepend `k` midpoint coordinates; at `k = 0` this is just the original query. -/
def pad (z : Fin n → K) : (k : ℕ) → Fin (n + k) → K
  | 0 => z
  | k + 1 => Fin.cons (1 / 2 : K) (pad z k)

private theorem interpolate_cons (A : (Fin (n + 1) → Bool) → Bool) (z : Fin n → K)
    [NeZero (2 : K)] :
    interpolate (Fin.cons (1/2 : K) z) A =
      (1/2 : K) * (interpolate z (slice A false) + interpolate z (slice A true)) := by
  unfold interpolate
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type_right, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Fintype.sum_congr
  intro s
  rw [Fintype.sum_bool]
  have ce (b : Bool) (x : Fin n → Bool) :
      Fin.consEquiv (fun _ : Fin (n + 1) => Bool) (b,x) = Fin.cons b x := rfl
  simp only [ce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, sub_half, slice]
  rw [← add_mul, add_comm, mul_left_comm, ← add_mul]; rfl

variable {p k q : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

private theorem two_ne_zero (hkp : 2 ^ (k + 1) < p) : (2 : K) ≠ 0 := by
  have h2p : 2 < p := lt_of_le_of_lt (Nat.pow_le_pow_right (n := 2) (by decide)
    (Nat.succ_le_succ (Nat.zero_le k))) hkp
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => h2p.not_ge (Nat.le_of_dvd (by decide) hd)
  simpa only [map_ofNat, map_zero] using (algebraMap (ZMod p) K).injective.ne h2

theorem interpolate_pad (hkp : 2 ^ k < p) (A : (Fin (n + k) → Bool) → Bool) (z : Fin n → K) :
    interpolate (pad z k) A =
      (1/2 : K) ^ k * eval z (fun s => (count k A s : ZMod p)) := by
  induction k with
  | zero =>
    simp only [pad, pow_zero, one_mul, eval_apply, weight, count, map_natCast,
      apply_ite (Nat.cast : ℕ → K), Nat.cast_one, Nat.cast_zero, interpolate]
    rfl
  | succ k ih =>
    have : NeZero (2 : K) := ⟨two_ne_zero hkp⟩
    have hkp' : 2 ^ k < p :=
      lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)) hkp
    rw [pad, interpolate_cons, ih hkp', ih hkp', ← mul_add, ← mul_assoc, ← pow_succ']
    have hcounts : (fun s : Fin n → Bool => (count (k + 1) A s : ZMod p)) =
        (fun s => (count k (slice A false) s : ZMod p)) +
          (fun s => (count k (slice A true) s : ZMod p)) := by
      funext s
      rw [Pi.add_apply, count, Nat.cast_add]
    rw [hcounts, map_add]

/-- Any separating family of tail queries lifts to an OR detector of the same size. -/
theorem exists_or_of_tail (hkp : 2 ^ k < p) (z : Fin q → Fin n → K)
    (hz : ∀ c : Table (ZMod p) n, (∀ i, eval (z i) c = 0) → c = 0) :
    ∃ w : Fin q → Fin (n + k) → K, ∀ A : (Fin (n + k) → Bool) → Bool,
      (∃ i, interpolate (w i) A ≠ 0) ↔ ∃ x, A x = true := by
  have hscale : (1/2 : K) ^ k ≠ 0 := by
    cases k with
    | zero => simp
    | succ k => exact pow_ne_zero _ (one_div_ne_zero (two_ne_zero hkp))
  refine ⟨fun i => pad (z i) k, fun A => ?_⟩
  rw [← pack_ne_zero_iff hkp]
  simp_rw [interpolate_pad hkp]
  constructor
  · rintro ⟨i, hi⟩ he
    exact hi (by rw [he, map_zero, mul_zero])
  · intro h
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hz _) h)
    exact ⟨i, mul_ne_zero hscale hi⟩

end RankBlock


namespace RankGreedy

open RankLinear PairOR

variable {p d n q k : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]

/-- A fixed family of MLE evaluations suffices whenever the budget covers all
vertices in blocks of `2 ^ k < p`. On a smaller cube we pack only `min n k` bits. -/
theorem block_fixed_queries_of_budget (hcard : Fintype.card K = p ^ d)
    (hk : 2 ^ k < p) (hq : 2 ^ n ≤ q * d * 2 ^ k) :
    ∃ z : Fin q → Fin n → K, ∀ A : (Fin n → Bool) → Bool,
      (∃ i, interpolate (z i) A ≠ 0) ↔ ∃ x, A x = true := by
  obtain ⟨_, _, alg, _⟩ := extension_of_card hcard
  let : Algebra (ZMod p) K := alg
  have hc : Fintype.card K = Fintype.card (ZMod p) ^ d := by
    simpa only [ZMod.card] using hcard
  obtain ⟨z, hz⟩ := separating_queries hc ((pow_two_budget_iff n k q d).mp hq)
  have hsmall : 2 ^ min n k < p :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right n k)).trans_lt hk
  have hsize : n - k + min n k = n := by omega
  have hw := RankBlock.exists_or_of_tail hsmall z hz
  rwa [hsize] at hw

/-- When the largest permitted block fills the full additive capacity `p - 1`,
adaptivity does not improve the exact budget. This includes characteristic two. -/
theorem block_adaptive_iff_budget (hcard : Fintype.card K = p ^ d)
    (hk : p - 1 = 2 ^ k) :
    (∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 2 ^ n ≤ q * d * (p - 1) := by
  constructor
  · rintro ⟨T, hc, _, hq⟩
    have h := T.extension_card_path_bound hcard hc
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hq _)))
  · intro h
    have hkp : 2 ^ k < p := hk ▸ Nat.sub_lt (Fact.out : p.Prime).pos (by decide : 0 < 1)
    rw [hk] at h
    obtain ⟨z, hz⟩ := block_fixed_queries_of_budget hcard hkp h
    exact Tree.of_mle z le_rfl hz

/-- The same exact budget for a fixed family of MLE evaluation points. -/
theorem block_fixed_iff_budget (hcard : Fintype.card K = p ^ d)
    (hk : p - 1 = 2 ^ k) :
    (∃ z : Fin q → Fin n → K, ∀ A : (Fin n → Bool) → Bool,
      (∃ i, interpolate (z i) A ≠ 0) ↔ ∃ x, A x = true) ↔ 2 ^ n ≤ q * d * (p - 1) := by
  constructor
  · rintro ⟨z, hz⟩
    exact (block_adaptive_iff_budget hcard hk).mp (Tree.of_mle z le_rfl hz)
  · rw [hk]
    have hkp : 2 ^ k < p := hk ▸ Nat.sub_lt (Fact.out : p.Prime).pos (by decide : 0 < 1)
    exact block_fixed_queries_of_budget hcard hkp

/-- The ceiling form nearest the query-complexity statement. -/
theorem block_adaptive_iff_ceiling (hcard : Fintype.card K = p ^ d)
    (hk : p - 1 = 2 ^ k) :
    (∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔
      (2 ^ n + (d * (p - 1) - 1)) / (d * (p - 1)) ≤ q := by
  obtain ⟨_, hd, _, _⟩ := extension_of_card hcard
  have hm : 0 < d * (p - 1) := Nat.mul_pos hd (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  rw [ceiling_budget_iff _ _ hm, block_adaptive_iff_budget hcard hk, Nat.mul_assoc]

end RankGreedy

namespace RankGreedy

open PairOR

theorem three_adaptive_iff_ceiling {K : Type} [Field K] [Fintype K] {n d q : ℕ}
    (hcard : Fintype.card K = 3^d) :
    (∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ (2^n + (2*d-1)) / (2*d) ≤ q := by
  simpa [Nat.mul_comm d 2] using
    (block_adaptive_iff_ceiling (n := n) (q := q) (k := 1) hcard rfl)

theorem twentySeven_four_optimal {K : Type} [Field K] [Fintype K]
    (hcard : Fintype.card K = 27) (q : ℕ) :
    (∃ T : Tree K (Fin 4 → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ 3 ≤ q := by
  simpa using (three_adaptive_iff_ceiling (K := K) (n := 4) (d := 3) (q := q) hcard)

/-- In any characteristic, doubling the unrestricted linear lower-bound
budget pays for the explicit dyadic MLE construction. -/
theorem dyadic_double_upper {p d n q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    (hcard : Fintype.card K = p^d) (h : 2^n ≤ q*d*(p-1)) :
    ∃ z : Fin (2*q) → Fin n → K, ∀ A : (Fin n → Bool) → Bool,
      (∃ i, interpolate (z i) A ≠ 0) ↔ ∃ x, A x = true := by
  exact block_fixed_queries_of_budget hcard
    ((dyadic_block_bounds (p := p)).1.trans_lt (Nat.sub_lt (Fact.out : p.Prime).pos (by decide)))
    (double_budget_of_linear h)

end RankGreedy


namespace RankGreedy

open PairOR

/-- Already on the zero table, every correct tree, even with arbitrary linear
rows, pays at least the ceiling budget. -/
theorem three_zero_path_ceiling {K : Type} [Field K] [Fintype K] {n d : ℕ}
    (hc : Fintype.card K = 3 ^ d) (T : Tree K (Fin n → Bool)) (h : T.Correct) :
    (2 ^ n + (2 * d - 1)) / (2 * d) ≤ (T.queries (fun _ => false)).length := by
  obtain ⟨_, hd, _⟩ := extension_of_card hc
  have bound := T.extension_card_path_bound hc h
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at bound
  rw [ceiling_budget_iff _ _ (Nat.mul_pos (by decide) hd), Nat.mul_comm 2 d, ← Nat.mul_assoc]
  exact bound

/-- A legal MLE tree attains that lower bound on its zero branch and never
spends more on any other table. -/
theorem three_attaining_tree {K : Type} [Field K] [Fintype K] {d : ℕ}
    (hc : Fintype.card K = 3 ^ d) (n : ℕ) :
    ∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      (∀ A, (T.queries A).length ≤ (2 ^ n + (2 * d - 1)) / (2 * d)) ∧
      (T.queries (fun _ => false)).length = (2 ^ n + (2 * d - 1)) / (2 * d) := by
  obtain ⟨T, ht, hm, hq⟩ := (three_adaptive_iff_ceiling (n := n) hc).mpr le_rfl
  exact ⟨T, ht, hm, hq, le_antisymm (hq _) (three_zero_path_ceiling hc T ht)⟩

/-- The exact least budget for deterministic adaptive MLE trees. -/
theorem three_adaptive_isLeast {K : Type} [Field K] [Fintype K] {d : ℕ}
    (hc : Fintype.card K = 3 ^ d) (n : ℕ) :
    IsLeast {q : ℕ | ∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q} ((2 ^ n + (2 * d - 1)) / (2 * d)) :=
  ⟨(three_adaptive_iff_ceiling hc).mpr le_rfl,
    fun _ h => (three_adaptive_iff_ceiling hc).mp h⟩

end RankGreedy
