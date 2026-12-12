import Mathlib.Computability.PartrecCode

open Nat.Partrec
open Nat.Partrec.Code

namespace EvalnTest

theorem zero_iff (k i : ℕ) : evaln k .zero i = some 0 ↔ i < k := by
  cases k with
  | zero => simp [evaln]
  | succ k => by_cases h : i ≤ k <;> simp [guard, h, evaln, Nat.lt_succ_iff]

theorem id_iff (k i : ℕ) : evaln k .id i = some i ↔ i < k := by
  cases k with
  | zero => simp [evaln]
  | succ k =>
    by_cases h : i ≤ k <;> simp [guard, h, Code.id, evaln, Nat.lt_succ_iff, Seq.seq, Nat.pair_unpair]

/-- The first coordinate is the low-order bit. -/
def rank : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, w => (w 0).toNat + 2 * rank (fun i => w i.succ)

theorem rank_lt {n : ℕ} (w : Fin n → Bool) : rank w < 2 ^ n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    specialize ih (fun i => w i.succ)
    have := Bool.toNat_le (w 0)
    rw [rank, Nat.pow_succ]
    omega

theorem rank_max (n : ℕ) : rank (fun _ : Fin n => true) + 1 = 2 ^ n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [rank, Nat.pow_succ]
    change 1 + 2 * rank (fun _ : Fin n => true) + 1 = _
    omega

theorem rank_injective (n : ℕ) : Function.Injective (@rank n) := by
  induction n with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro x y h
    rw [rank, rank] at h
    have hx := Bool.toNat_le (x 0)
    have hy := Bool.toNat_le (y 0)
    have htail : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) := ih (by omega)
    have hhead : x 0 = y 0 := by
      have h' : (x 0).toNat = (y 0).toNat := by omega
      cases h1 : x 0 <;> cases h2 : y 0 <;> simp_all
    funext i
    exact Fin.cases hhead (fun j => congrFun htail j) i

theorem affine_injective (n d s : ℕ) (hd : 0 < d) :
    Function.Injective (fun w : Fin n → Bool => s + d * rank w) :=
  fun _ _ h => rank_injective n (Nat.mul_left_cancel hd (Nat.add_left_cancel h))

theorem affine_iff (n d s k : ℕ) :
    (∀ w : Fin n → Bool, s + d * rank w < k) ↔ s + d * (2 ^ n - 1) + 1 ≤ k := by
  constructor
  · intro h
    specialize h (fun _ => true)
    rw [← rank_max n, Nat.add_sub_cancel]
    exact h
  · intro h w
    have hr : rank w ≤ 2 ^ n - 1 := Nat.le_sub_one_of_lt (rank_lt w)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left d hr) s) h

theorem dense_zero (n k : ℕ) :
    (∀ w : Fin n → Bool, evaln k .zero (rank w) = some 0) ↔ 2 ^ n ≤ k := by
  simp only [zero_iff]
  have hp := Nat.two_pow_pos n
  simpa [Nat.sub_add_cancel hp] using affine_iff n 1 0 k

theorem dense_id (n k : ℕ) :
    (∀ w : Fin n → Bool, evaln k .id (rank w) = some (rank w)) ↔ 2 ^ n ≤ k := by
  simp only [id_iff, ← zero_iff]
  exact dense_zero n k

theorem sparse_zero (n k : ℕ) :
    (∀ w : Fin n → Bool, evaln k .zero (2 * rank w) = some 0) ↔ 2 * 2 ^ n - 1 ≤ k := by
  simp only [zero_iff]
  have hp := Nat.two_pow_pos n
  have h := affine_iff n 2 0 k
  simp only [Nat.zero_add] at h
  rw [h]
  omega

theorem sparse_id (n k : ℕ) :
    (∀ w : Fin n → Bool, evaln k .id (2 * rank w) = some (2 * rank w)) ↔
      2 * 2 ^ n - 1 ≤ k := by
  simp only [id_iff, ← zero_iff]
  exact sparse_zero n k

theorem collide (n : ℕ) :
    (∀ _w : Fin (n+1) → Bool, evaln 1 .id 0 = some 0 ∧ evaln 1 .zero 0 = some 0) ∧
    ¬Function.Injective (fun _ : Fin (n+1) → Bool => (0 : ℕ)) := by
  refine ⟨fun _ => ⟨(id_iff 1 0).mpr (by decide), (zero_iff 1 0).mpr (by decide)⟩, ?_⟩
  intro h
  have he : (fun _ : Fin (n+1) => true) = fun _ => false := h rfl
  have hc : true = false := congrFun he 0
  cases hc

example : rank (fun i : Fin 0 => i.elim0) = 0 := rfl
example : evaln 0 .zero 0 = Option.none ∧ evaln 0 .id 0 = Option.none := by simp [evaln]
example : evaln 1 .zero 0 = some 0 ∧ evaln 1 .id 0 = some 0 := by simp [zero_iff, id_iff]
example : ¬(∀ w : Fin 3 → Bool, evaln 8 .zero (2 * rank w) = some 0) := by
  rw [sparse_zero]; decide

end EvalnTest
