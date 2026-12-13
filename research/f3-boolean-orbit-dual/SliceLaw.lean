import OrbitAction
set_option autoImplicit false
open scoped BigOperators

namespace OrbitAction
theorem sum_invariant {n : Nat} (H : Query n → Nat) (q r : Query n) (hq : dim q = dim r) :
    (∑ g : Sym n, H (actQ g q)) = ∑ g : Sym n, H (actQ g r) := by
  obtain ⟨h, rfl⟩ := match_dim q r hq
  have hh := Equiv.sum_comp (rightEquiv h) (fun g : Sym n => H (actQ g q))
  simp only [rightEquiv_action] at hh
  exact hh.symm

theorem sum_slice_permuted {n : Nat} (H : Query n → Nat) (g : Sym n) (d : Nat) :
    (∑ q ∈ slice n d, H (actQ g q)) = ∑ q ∈ slice n d, H q := by
  have hh := Equiv.sum_comp (equivQ g) (fun q : Query n => if dim q = d then H q else 0)
  change (∑ q : Query n, if dim (actQ g q) = d then H (actQ g q) else 0) = _ at hh
  simp only [dim_action] at hh
  simpa only [slice, Finset.sum_filter] using hh

theorem exact_orbit_average {n : Nat} (H : Query n → Nat) (q : Query n) :
    (slice n (dim q)).card * (∑ g : Sym n, H (actQ g q)) =
      Fintype.card (Sym n) * ∑ p ∈ slice n (dim q), H p := by
  let s := slice n (dim q)
  change s.card * _ = Fintype.card (Sym n) * ∑ p ∈ s, H p
  calc
    _ = ∑ p ∈ s, ∑ g : Sym n, H (actQ g p) := by
      have hconst : (∑ _p ∈ s, ∑ g : Sym n, H (actQ g q)) = s.card * (∑ g : Sym n, H (actQ g q)) := by simp
      rw [← hconst]
      apply Finset.sum_congr rfl
      intro p hp
      exact sum_invariant H q p (by simpa [s, slice, eq_comm] using hp)
    _ = ∑ g : Sym n, ∑ p ∈ s, H (actQ g p) := Finset.sum_comm
    _ = ∑ _g : Sym n, ∑ p ∈ s, H p := by
      apply Finset.sum_congr rfl
      intro g _
      exact sum_slice_permuted H g _
    _ = _ := by simp

theorem dim_le {n : Nat} (q : Query n) : dim q ≤ n := by
  have h := Finset.card_filter_le (α := Fin n) (s := Finset.univ) (fun i => q i = none)
  simpa [free, dim] using h

theorem transfer_cap {n : Nat} (H : Query n → Nat) (B : Nat)
    (h : ∀ d ≤ n, (∑ q ∈ slice n d, H q) ≤ B * (slice n d).card) (q : Query n) :
    (∑ g : Sym n, H (actQ g q)) ≤ Fintype.card (Sym n) * B := by
  have hm : q ∈ slice n (dim q) := by simp [slice]
  have hk := h (dim q) (dim_le q)
  have hp : 0 < (slice n (dim q)).card := Finset.card_pos.mpr ⟨q, hm⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [exact_orbit_average]
  calc
    _ ≤ Fintype.card (Sym n) * (B * (slice n (dim q)).card) := Nat.mul_le_mul_left _ hk
    _ = _ := by ac_rfl

def inFace {n : Nat} (q : Query n) (v : Vertex n) : Bool :=
  (List.finRange n).all (fun i => q i == none || q i == some (v i))

def faceCoeff {n : Nat} (q : Query n) : F :=
  ∏ i, if q i = none then (-1 : F) else 1

theorem faceCoeff_ne_zero {n : Nat} (q : Query n) : faceCoeff q ≠ 0 := by
  apply Finset.prod_ne_zero_iff.2
  intro i _
  split <;> decide

theorem coord_cases (x : Option Bool) (b : Bool) :
    coord x b = if x == none || x == some b then (if x = none then (-1 : F) else 1) else 0 := by
  cases b <;> cases x with
  | none => decide
  | some x => cases x <;> decide

theorem prod_cases {n : Nat} (q : Query n) (v : Vertex n) :
    (∏ i, coord (q i) (v i)) = if inFace q v then faceCoeff q else 0 := by
  by_cases h : inFace q v = true
  · simp only [h, ite_true]
    apply Finset.prod_congr rfl
    intro i _
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    rw [coord_cases, hi]
    rfl
  · have hh : ¬ ∀ i ∈ List.finRange n, (q i == none || q i == some (v i)) = true :=
      fun ht => h (List.all_eq_true.mpr ht)
    obtain ⟨i, hi⟩ := not_forall.mp hh
    obtain ⟨_, hn⟩ := Classical.not_imp.mp hi
    simp only [h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [coord_cases]
    split
    · rename_i hh
      exact (hn hh).elim
    · rfl

def faceCount {n : Nat} (f : Table n) (q : Query n) : Nat :=
  ∑ v : Vertex n, if f v && inFace q v then 1 else 0

def response {n : Nat} (f : Table n) (q : Query n) : Nat :=
  if faceCount f q % 3 = 0 then 0 else 1

theorem eval_as_count {n : Nat} (f : Table n) (q : Query n) :
    eval f q = faceCoeff q * (faceCount f q : F) := by
  unfold eval faceCount
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [prod_cases]
  cases hf : f v <;> cases hm : inFace q v <;> simp

theorem response_indicator {n : Nat} (f : Table n) (q : Query n) :
    (response f q : ℚ) = AdaptiveOR.hitWeight (eval f q) := by
  have hval (k : Nat) : (k : F) = 0 ↔ k % 3 = 0 := by
    rw [← ZMod.val_eq_zero, ZMod.val_natCast]
  rw [eval_as_count]
  simp [response, AdaptiveOR.hitWeight, mul_eq_zero, faceCoeff_ne_zero, hval]
end OrbitAction
