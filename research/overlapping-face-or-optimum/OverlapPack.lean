import GreedyOR
import OverlapAnchor

/-!
# Packing after ruling out the anchor face

A zero anchor removes exactly `2 ^ b` possible accepting entries per suffix.
The midpoint identity itself needs only invertibility of two; the bound on
the remaining count is used solely to rule out modular cancellation.
-/

namespace OverlapPack

open PairOR RankLinear

variable {n m b r : ℕ}

private def cut (A : (Fin (n + 1) → Bool) → Bool) (u : Bool) (x : Fin n → Bool) : Bool :=
  A (Fin.cons u x)

private theorem count_succ (k : ℕ) (A : (Fin (n + (k + 1)) → Bool) → Bool)
    (s : Fin n → Bool) :
    RankBlock.count (k + 1) A s =
      RankBlock.count k (cut A false) s + RankBlock.count k (cut A true) s := by
  rw [RankBlock.count]
  rfl

private theorem all_zero_iff (k : ℕ) (A : (Fin (n + k) → Bool) → Bool) :
    (∀ s : Fin n → Bool, RankBlock.count k A s = 0) ↔ ∀ x, A x = false := by
  induction k with
  | zero => simp [RankBlock.count]
  | succ k ih =>
    simp only [count_succ, Nat.add_eq_zero_iff, forall_and, ih]
    change _ ↔ ∀ x : Fin (n + k + 1) → Bool, A x = false
    rw [Fin.forall_fin_succ_pi, Bool.forall_bool]
    rfl

/-- At each step the false slice inherits the anchor, and the true slice
has the ordinary full-block bound. -/
theorem count_le {A : (Fin (m + (b + r)) → Bool) → Bool}
    (ha : ∀ x, OverlapAnchor.restrict A x = false) (s : Fin m → Bool) :
    RankBlock.count (b + r) A s ≤ 2 ^ (b + r) - 2 ^ b := by
  induction r with
  | zero =>
    have h : ∀ x, A x = false := ha
    rw [(all_zero_iff (b + 0) A).mpr h s]
    exact Nat.zero_le _
  | succ r ih =>
    change RankBlock.count ((b + r) + 1) A s ≤ 2 ^ ((b + r) + 1) - 2 ^ b
    rw [count_succ, pow_succ, Nat.mul_two]
    have hf := ih (A := cut A false) ha
    have ht := RankBlock.count_le (b + r) (cut A true) s
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right b r)
    omega

/-- Once the anchor is empty, the packed counts detect emptiness even if
the full block has at least `p` entries. Primality is not needed here. -/
theorem zero_of_packed_zero {p : ℕ} {A : (Fin (m + (b + r)) → Bool) → Bool}
    (hcap : 2 ^ (b + r) - 2 ^ b ≤ p - 1)
    (ha : ∀ x, OverlapAnchor.restrict A x = false)
    (hz : ∀ s : Fin m → Bool, (RankBlock.count (b + r) A s : ZMod p) = 0) :
    ∀ x, A x = false := by
  apply (all_zero_iff (b + r) A).mp
  intro s
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have hle := (count_le ha s).trans hcap
  have hge := Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp (hz s))
  omega

variable {K : Type} [Field K] [NeZero (2 : K)]

private theorem interpolate_cons (A : (Fin (n + 1) → Bool) → Bool) (z : Fin n → K) :
    interpolate (Fin.cons (1/2 : K) z) A =
      (1/2 : K) * (interpolate z (cut A false) + interpolate z (cut A true)) := by
  unfold interpolate
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type_right, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Fintype.sum_congr
  intro s
  rw [Fintype.sum_bool]
  have ce (b : Bool) (x : Fin n → Bool) :
      Fin.consEquiv (fun _ : Fin (n+1) => Bool) (b,x) = Fin.cons b x := rfl
  simp only [ce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, sub_half, cut]
  rw [← add_mul, add_comm, mul_left_comm, ← add_mul]; rfl

variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- The midpoint identity holds for blocks of any size, including those
whose unconditioned count can wrap around the characteristic. -/
theorem interpolate_pad (A : (Fin (n + k) → Bool) → Bool) (z : Fin n → K) :
    interpolate (RankBlock.pad z k) A =
      (1/2 : K) ^ k * eval z (fun s => (RankBlock.count k A s : ZMod p)) := by
  induction k with
  | zero =>
    simp only [RankBlock.pad, pow_zero, one_mul, eval_apply, weight, RankBlock.count,
      map_natCast, apply_ite (Nat.cast : ℕ → K), Nat.cast_one, Nat.cast_zero, interpolate]
    rfl
  | succ k ih =>
    rw [RankBlock.pad, interpolate_cons, ih, ih, ← mul_add, ← mul_assoc, ← pow_succ']
    have hcounts : (fun s : Fin n → Bool => (RankBlock.count (k + 1) A s : ZMod p)) =
        (fun s => (RankBlock.count k (cut A false) s : ZMod p)) +
          (fun s => (RankBlock.count k (cut A true) s : ZMod p)) := by
      funext s
      rw [Pi.add_apply, count_succ, Nat.cast_add]
    rw [hcounts, map_add]

end OverlapPack
