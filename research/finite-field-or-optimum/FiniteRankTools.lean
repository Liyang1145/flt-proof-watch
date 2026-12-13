import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


namespace RankAvoid

variable {K : Type*} [Field K] {n : ℕ}

private def extension (f : (Fin n → Bool) → K) (z : Fin n → K) : K :=
  ∑ x, f x * ∏ i, if x i then z i else 1 - z i

private def slice (f : (Fin (n + 1) → Bool) → K) (b : Bool) (x : Fin n → Bool) : K :=
  f (Fin.cons b x)

private theorem extension_cons (f : (Fin (n + 1) → Bool) → K) (a : K) (z : Fin n → K) :
    extension f (Fin.cons a z) =
      extension (slice f true) z * a + extension (slice f false) z * (1 - a) := by
  unfold extension
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
  have hcons (b : Bool) (x : Fin n → Bool) :
      Fin.consEquiv (fun _ : Fin (n + 1) => Bool) (b, x) = Fin.cons b x := rfl
  simp only [hcons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, slice, Finset.mul_sum, mul_assoc, mul_comm]

/-- A nonzero affine function has at most one root. For a nonzero constant the
expression for the forbidden value is still defined and can harmlessly be avoided. -/
private theorem affine_ne_zero (p : Bool → K) (b : Bool) (hb : p b ≠ 0) {a : K}
    (ha : a ≠ p false / (p false - p true)) :
    p true * a + p false * (1 - a) ≠ 0 := by
  intro hz
  have h : p false = a * (p false - p true) := by
    rw [mul_sub, mul_comm a, mul_comm a, eq_sub_iff_add_eq]
    rw [mul_sub, mul_one, ← add_sub_assoc, sub_eq_zero, add_comm] at hz
    exact hz
  have hd : p false - p true ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    cases b with
    | false => exact hb h
    | true => exact hb ((sub_eq_zero.mp he).symm.trans h)
  exact ha ((eq_div_iff hd).mpr h.symm)

/-- Fewer nonzero Boolean tables than field elements admit a common point at which
all their multilinear extensions are nonzero. -/
theorem exists_point {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (S : Finset ((Fin n → Bool) → K))
    (h0 : ∀ f ∈ S, f ≠ 0) (hs : S.card < Fintype.card K) :
    ∃ z : Fin n → K, ∀ f ∈ S, (∑ x, f x * ∏ i, if x i then z i else 1 - z i) ≠ 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro f hf
    rw [Fintype.sum_unique, Fin.prod_univ_zero, mul_one]
    intro he
    apply h0 f hf
    funext x
    exact (congrArg f (Subsingleton.elim x _)).trans he
  | succ n ih =>
    -- Keep just one nonzero slice of each table; the induction hypothesis
    -- keeps all those slices nonzero at the same tail point.
    have hn : ∀ f : ↥S, ∃ b, slice f.1 b ≠ 0 := by
      intro f
      by_contra h
      apply h0 f.1 f.2
      funext x
      have he : slice f.1 (x 0) = 0 := not_not.mp (not_exists.mp h (x 0))
      simpa [slice] using congrFun he (Fin.tail x)
    obtain ⟨pick, hpick⟩ := Classical.axiomOfChoice hn
    let part (f : ↥S) := slice f.1 (pick f)
    have ht : ∀ g ∈ S.attach.image part, g ≠ 0 := by
      intro g hg
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hg
      exact hpick f
    obtain ⟨z, hz⟩ := ih (S.attach.image part) ht
      (lt_of_le_of_lt Finset.card_image_le (by rwa [Finset.card_attach]))
    -- Each table now forbids at most one value of the first coordinate.
    let p (f : (Fin (n + 1) → Bool) → K) (b : Bool) := extension (slice f b) z
    let bad (f : (Fin (n + 1) → Bool) → K) := p f false / (p f false - p f true)
    have hc : (S.image bad).card < (Finset.univ : Finset K).card :=
      lt_of_le_of_lt Finset.card_image_le hs
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    refine ⟨Fin.cons a z, ?_⟩
    intro f hf
    change extension f (Fin.cons a z) ≠ 0
    rw [extension_cons]
    apply affine_ne_zero (p f) (pick ⟨f, hf⟩)
    · exact hz _ (Finset.mem_image_of_mem part (Finset.mem_attach S ⟨f, hf⟩))
    · intro he
      exact ha (he.symm ▸ Finset.mem_image_of_mem bad hf)

end RankAvoid


open Module

/-- A family separating every subspace of dimension at most `d` can eliminate at least
`min d (finrank F W)` dimensions from any residual space `W` in one query.
No dimension assumption on the target is needed. -/
theorem exists_query_rank_drop {F V K Q : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup K] [Module F K]
    (L : Q → V →ₗ[F] K) (d : ℕ)
    (h : ∀ U : Submodule F V, finrank F U ≤ d → ∃ i, Function.Injective ((L i) ∘ U.subtype))
    (W : Submodule F V) :
    ∃ i, finrank F ↥(W ⊓ LinearMap.ker (L i)) ≤ finrank F W - d := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (min_le_right d (finrank F W))
  let U := (Submodule.span F (Set.range b)).map W.subtype
  have hUW : U ≤ W := W.map_subtype_le _
  have hdim : finrank F U = min d (finrank F W) := by
    unfold U
    rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hb,
      Fintype.card_fin]
  obtain ⟨i, hi⟩ := h U (hdim.trans_le (min_le_left _ _))
  refine ⟨i, ?_⟩
  have hd : Disjoint U (LinearMap.ker (L i)) := by
    apply LinearMap.disjoint_ker_iff_injOn.mpr
    intro x hx y hy hxy
    exact congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hsum : finrank F U + finrank F ↥(W ⊓ LinearMap.ker (L i)) ≤ finrank F W := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, (hd.mono_right inf_le_right).eq_bot,
      finrank_bot, add_zero]
    exact Submodule.finrank_mono (sup_le hUW inf_le_left)
  omega


/-- If one query always cuts the residual dimension by at least `d` (or kills it),
then a budget of `q * d` dimensions suffices for a fixed tuple of `q` queries
whose common kernel is trivial. -/
theorem exists_queries_of_rank_drop {F V K Q : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup K] [Module F K]
    (L : Q → V →ₗ[F] K) (d q : ℕ)
    (hdrop : ∀ W : Submodule F V, ∃ i, Module.finrank F ↥(W ⊓ LinearMap.ker (L i)) ≤
      Module.finrank F W - d)
    (hbudget : Module.finrank F V ≤ q * d) :
    ∃ z : Fin q → Q, ∀ x : V, (∀ i, L (z i) x = 0) → x = 0 := by
  have aux (m : ℕ) (W : Submodule F V) (hW : Module.finrank F W ≤ m * d) :
      ∃ z : Fin m → Q, ∀ x ∈ W, (∀ i, L (z i) x = 0) → x = 0 := by
    induction m generalizing W with
    | zero =>
      rw [Nat.zero_mul] at hW
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
      refine ⟨Fin.elim0, fun x hx _ => ?_⟩
      rwa [hbot, Submodule.mem_bot] at hx
    | succ m ih =>
      obtain ⟨i, hi⟩ := hdrop W
      rw [Nat.succ_mul] at hW
      obtain ⟨z, hz⟩ := ih (W ⊓ LinearMap.ker (L i)) (hi.trans (Nat.sub_le_iff_le_add.mpr hW))
      refine ⟨Fin.cons i z, fun x hx h => hz x ⟨hx, LinearMap.mem_ker.mpr ?_⟩ ?_⟩
      · simpa only [Fin.cons_zero] using h 0
      · intro j
        simpa only [Fin.cons_succ] using h j.succ
  obtain ⟨z, hz⟩ := aux q ⊤ (by rwa [finrank_top])
  exact ⟨z, fun x => hz x Submodule.mem_top⟩


open Module

/-- The matching lower bound for separating *all* vectors, as opposed to a Boolean subset. -/
theorem rank_budget_of_queries {F V K Q : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup K] [Module F K] [FiniteDimensional F K]
    (L : Q → V →ₗ[F] K) (q : ℕ)
    (h : ∃ z : Fin q → Q, ∀ x : V, (∀ i, L (z i) x = 0) → x = 0) :
    finrank F V ≤ q * finrank F K := by
  obtain ⟨z, hz⟩ := h
  let A : V →ₗ[F] (Fin q → K) := LinearMap.pi (fun i => L (z i))
  have hi : Function.Injective A :=
    LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr fun x hx =>
      hz x (fun i => congrFun hx i)
  simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi


namespace PairOR

/-- Cardinality alone determines the positive dimension over the prime subfield. -/
theorem extension_of_card {p d : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = p ^ d) :
    CharP K p ∧ 0 < d ∧ ∃ _ : Algebra (ZMod p) K, Module.finrank (ZMod p) K = d := by
  have hc : CharP K p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    apply eq_zero_of_pow_eq_zero (n := d)
    rw [← Nat.cast_pow, ← hK, Nat.cast_card_eq_zero]
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  have hd : Module.finrank (ZMod p) K = d := by
    apply (Nat.pow_right_inj (Fact.out : p.Prime).one_lt).mp
    simpa only [ZMod.card, hK] using (Module.card_eq_pow_finrank (K := ZMod p) (V := K)).symm
  refine ⟨hc, ?_, inferInstance, hd⟩
  exact Nat.pos_of_ne_zero fun h => Fintype.one_lt_card.ne' (hK.trans (by rw [h, pow_zero]))

/-- The 2^k-vertex packing threshold also holds for cubes smaller than one block:
then the right side just requires a positive budget. -/
theorem pow_two_budget_iff (n k q d : ℕ) :
    2 ^ n ≤ q * d * 2 ^ k ↔ 2 ^ (n - k) ≤ q * d := by
  rcases le_total k n with h | h
  · conv_rhs => rw [← Nat.mul_le_mul_right_iff (show 0 < 2 ^ k from Nat.pow_pos (by decide))]
    rw [← pow_add, Nat.sub_add_cancel h]
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    constructor
    · intro hle
      exact Nat.one_le_iff_ne_zero.mpr fun hz => by
        rw [hz, zero_mul] at hle
        exact (Nat.pow_pos (by decide : 0 < 2)).not_ge hle
    · intro hle
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
        (Nat.le_mul_of_pos_left _ hle)

/-- In characteristic three a single midpoint packs a pair. -/
theorem three_budget_iff (n q d : ℕ) :
    2 ^ n ≤ q * d * (3 - 1) ↔ 2 ^ (n - 1) ≤ q * d :=
  pow_two_budget_iff n 1 q d

/-- For a zero-dimensional cube there is a single Boolean input. -/
theorem three_zero_budget_iff (q : ℕ) {d : ℕ} (hd : 0 < d) :
    2 ^ 0 ≤ q * d * (3 - 1) ↔ 0 < q := by
  rw [three_budget_iff]
  change 0 < q * d ↔ 0 < q
  rw [Nat.mul_pos_iff_of_pos_right hd]

/-- Ceiling form of the extension-field budget, with no rounding assumption. -/
theorem ceiling_budget_iff (N q : ℕ) {m : ℕ} (hm : 0 < m) :
    (N + (m - 1)) / m ≤ q ↔ N ≤ q * m := by
  rw [Nat.div_le_iff_le_mul_add_pred hm, Nat.add_le_add_iff_right, Nat.mul_comm m q]

end PairOR


namespace PairOR

/-- Largest power of two that fits strictly below the characteristic. -/
theorem dyadic_block_bounds {p : ℕ} [Fact p.Prime] :
    2 ^ (p - 1).log2 ≤ p - 1 ∧ p - 1 < 2 * 2 ^ (p - 1).log2 := by
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  exact ⟨Nat.log2_self_le hp.ne', by
    rw [Nat.mul_comm, ← pow_succ]
    exact Nat.lt_log2_self⟩

/-- Doubling a feasible unrestricted linear budget always pays for
dyadic packing, even when (p-1) itself is not a power of two. -/
theorem double_budget_of_linear {p d q N : ℕ} [Fact p.Prime]
    (h : N ≤ q * d * (p - 1)) :
    N ≤ (2 * q) * d * 2 ^ (p - 1).log2 := by
  have hh := h.trans (Nat.mul_le_mul_left _ (dyadic_block_bounds (p := p)).2.le)
  rwa [← Nat.mul_assoc, Nat.mul_comm (q * d) 2, ← Nat.mul_assoc] at hh

/-- Finite extension of degree d: the dyadic upper and linear lower ceilings
agree within a factor two, with no additive rounding loss. -/
theorem dyadic_ceiling_bounds {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (N : ℕ) :
    let a := d * (p - 1)
    let b := d * 2 ^ (p - 1).log2
    (N + (a - 1)) / a ≤ (N + (b - 1)) / b ∧
      (N + (b - 1)) / b ≤ 2 * ((N + (a - 1)) / a) := by
  dsimp only
  have ha : 0 < d * (p - 1) :=
    Nat.mul_pos hd (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  have hb : 0 < d * 2 ^ (p - 1).log2 := Nat.mul_pos hd (Nat.pow_pos (by decide))
  constructor
  · apply (ceiling_budget_iff _ _ ha).mpr
    exact ((ceiling_budget_iff _ _ hb).mp le_rfl).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d (dyadic_block_bounds (p := p)).1))
  · apply (ceiling_budget_iff _ _ hb).mpr
    rw [← Nat.mul_assoc]
    apply double_budget_of_linear (p := p)
    rw [Nat.mul_assoc]
    exact (ceiling_budget_iff _ _ ha).mp le_rfl

end PairOR


namespace RankLinear
open Finset

abbrev Table (F : Type*) (n : ℕ) := (Fin n → Bool) → F

def weight {K : Type*} [Field K] {n : ℕ} (z : Fin n → K) (b : Fin n → Bool) : K :=
  ∏ i : Fin n, if b i then z i else 1-z i

/-- Multilinear evaluation of a base-field-valued table, linear over the base field. -/
def eval {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ} (z : Fin n → K) :
    Table F n →ₗ[F] K where
  toFun x := ∑ b, algebraMap F K (x b) * weight z b
  map_add' x y := by
    simp [map_add, add_mul, sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [mul_assoc]

theorem eval_apply {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (z : Fin n → K) (x : Table F n) :
    eval z x = ∑ b, algebraMap F K (x b) * weight z b := rfl

theorem finrank_table (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (Table F n) = 2^n := by
  simp [Table]

end RankLinear

namespace RankLinear
open Finset

theorem subspace_separating_of_avoid {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra F K] {n d : ℕ}
    (hcard : Fintype.card K = Fintype.card F ^ d)
    (avoid : ∀ (S : Finset (Table K n)), (∀ f ∈ S, f ≠ 0) →
      S.card < Fintype.card K → ∃ z : Fin n → K, ∀ f ∈ S, (∑ x, f x * weight z x) ≠ 0)
    (U : Submodule F (Table F n)) (hrank : Module.finrank F U ≤ d) :
    ∃ z : Fin n → K, Function.Injective (eval z ∘ U.subtype) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  let emb (u : U) : Table K n := fun x => algebraMap F K (u.val x)
  let S : Finset (Table K n) := (univ.erase (0 : U)).image emb
  have hnz : ∀ f ∈ S, f ≠ 0 := by
    intro _ h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    intro hu0
    apply (mem_erase.mp hu).1
    apply Subtype.ext
    funext x
    exact (algebraMap F K).injective (by
      change (algebraMap F K) (u.val x) = (algebraMap F K) (0 : F)
      simpa only [emb, Pi.zero_apply, map_zero] using congrFun hu0 x)
  have hsize : S.card < Fintype.card K := by
    refine card_image_le.trans_lt ?_
    rw [card_erase_of_mem (mem_univ (0 : U)), card_univ, Module.card_eq_pow_finrank (K := F), hcard]
    have hk : Fintype.card F ^ Module.finrank F U ≤ Fintype.card F ^ d :=
      Nat.pow_le_pow_right Fintype.card_pos hrank
    have hp : 0 < Fintype.card F ^ Module.finrank F U := pow_pos Fintype.card_pos _
    omega
  obtain ⟨z, hz⟩ := avoid S hnz hsize
  refine ⟨z, ?_⟩
  intro u v h
  by_contra hne
  have hd : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hm : emb (u-v) ∈ S := mem_image.mpr ⟨u-v, mem_erase.mpr ⟨hd,mem_univ _⟩, rfl⟩
  apply hz _ hm
  change eval z ((u-v).val) = 0
  change eval z u.val = eval z v.val at h
  change eval z (u.val-v.val) = 0
  rw [map_sub, h, sub_self]

end RankLinear
