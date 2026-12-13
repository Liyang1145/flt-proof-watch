import OrbitDual
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
open scoped BigOperators
namespace OrbitAction
open AdaptiveOR

abbrev TensorVertex (n b : Nat) := Fin b → Vertex n
abbrev TensorQuery (n b : Nat) := Fin b → Query n
abbrev TensorTable (n b : Nat) := TensorVertex n b → Bool
abbrev TensorWitness (n b : Nat) := Fin b → Witness n

def tensorEval {n b : Nat} (f : TensorTable n b) (q : TensorQuery n b) : F :=
  ∑ x : TensorVertex n b, if f x then (∏ j, ∏ i, coord (q j i) (x j i)) else 0

def tensorWorld {n b : Nat} (masks : Fin 5 → Nat) (w : TensorWitness n b) : TensorTable n b :=
  fun x => decide (∀ j, world masks (w j) (x j) = true)

def tensorWeight {n b : Nat} (tickets : Fin 5 → Nat) (den : Nat) (w : TensorWitness n b) : ℚ :=
  ∏ j, weight tickets den (w j)

theorem tensor_law {n b : Nat} (tickets : Fin 5 → Nat) (den : Nat) (hd : 0 < den)
    (ht : (∑ i, tickets i) = den) : Law (tensorWeight (n := n) (b := b) tickets den) := by
  have hh := weight_law (n := n) tickets den hd ht
  constructor
  · intro x
    exact Finset.prod_nonneg fun j _ => hh.1 (x j)
  · unfold tensorWeight
    rw [← Fintype.prod_sum]
    simp [hh.2]

theorem tensor_positive {n b : Nat} (masks : Fin 5 → Nat)
    (hn : ∀ i : Fin 5, ∃ v : Vertex n, fromMask (masks i) v = true) (w : TensorWitness n b) :
    tensorWorld masks w ≠ (fun _ => false) := by
  have he (i : Fin b) : ∃ x : Vertex n, world masks (w i) x = true := by
    by_contra! h
    exact world_nonzero masks hn (w i) (funext fun x => Bool.eq_false_iff.mpr (h x))
  choose x hx using he
  intro h
  have hh := congrFun h x
  simp [tensorWorld, hx] at hh

theorem tensor_factor {n b : Nat} (masks : Fin 5 → Nat) (w : TensorWitness n b)
    (q : TensorQuery n b) :
    tensorEval (tensorWorld masks w) q = ∏ j, eval (world masks (w j)) (q j) := by
  simp only [tensorEval, eval, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∀ j, world masks (w j) (x j) = true
  · simp [tensorWorld, hx]
  · obtain ⟨j, hj⟩ := not_forall.mp hx
    have hz : (∏ j, if world masks (w j) (x j) then (∏ i, coord (q j i) (x j i)) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [tensorWorld, hx, hz]

theorem tensor_zero {n b : Nat} (q : TensorQuery n b) :
    tensorEval (fun _ => false) q = 0 := by simp [tensorEval]

private theorem hit_product {b : Nat} (x : Fin b → F) :
    (hitWeight (∏ j, x j) : ℚ) = ∏ j, hitWeight (x j) := by
  by_cases hx : ∀ j, x j ≠ 0
  · have hh : (∏ j, x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx j
    simp [hitWeight, hh, hx]
  · obtain ⟨j, hj⟩ := not_forall.mp hx
    have h0 : x j = 0 := not_ne_iff.mp hj
    have hl : (∏ j, x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    have hr : (∏ j, (hitWeight (x j) : ℚ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hitWeight, h0])
    rw [hl, hr]
    simp [hitWeight]

private theorem prod_mono_nonneg {I : Type*} [Fintype I] (f g : I → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    (∏ i, f i) ≤ ∏ i, g i := by
  classical
  have h (s : Finset I) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact mul_le_mul (hfg i) ih (Finset.prod_nonneg fun j _ => hf j) ((hf i).trans (hfg i))
  exact h Finset.univ

theorem tensor_cap {n b : Nat} (masks tickets : Fin 5 → Nat) (den cap : Nat)
    (hd : 0 < den) (ht : (∑ i, tickets i) = den)
    (h : ∀ d ≤ n, (∑ q ∈ slice n d, profile masks tickets q) ≤ cap * (slice n d).card)
    (q : TensorQuery n b) :
    (∑ w : TensorWitness n b, tensorWeight tickets den w *
      hitWeight (tensorEval (tensorWorld masks w) q)) ≤ ((cap : ℚ) / den)^b := by
  have hw := weight_law (n := n) tickets den hd ht
  calc
    _ = ∑ w : TensorWitness n b, ∏ j, weight tickets den (w j) *
        hitWeight (eval (world masks (w j)) (q j)) := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [tensorWeight, tensor_factor, hit_product, Finset.prod_mul_distrib]
    _ = ∏ j, ∑ w : Witness n, weight tickets den w * hitWeight (eval (world masks w) (q j)) :=
      (Fintype.prod_sum fun (j : Fin b) (w : Witness n) =>
        weight tickets den w * hitWeight (eval (world masks w) (q j))).symm
    _ ≤ ∏ _j : Fin b, (cap : ℚ) / den := by
      apply prod_mono_nonneg
      · intro j
        exact Finset.sum_nonneg fun w _ => mul_nonneg (hw.1 w) (hit_nonneg _)
      · intro j
        exact hit_weight_cap masks tickets den cap hd h (q j)
    _ = _ := by simp [div_pow]

def tensorAccept {n b : Nat} {S : Type*} [Fintype S] (r : S → ℚ)
    (alg : S → Tree (TensorQuery n b) F) (f : TensorTable n b) : ℚ :=
  approval r alg (tensorEval f)

theorem tensor_accept_zero {n b : Nat} {S : Type*} [Fintype S] (r : S → ℚ)
    (alg : S → Tree (TensorQuery n b) F) :
    tensorAccept r alg (fun _ => false) = approval r alg (fun _ => 0) := by
  unfold tensorAccept
  congr 1
  funext q
  exact tensor_zero q

theorem exponential_lower {n b : Nat} (masks tickets : Fin 5 → Nat) (den cap : Nat)
    (hd : 0 < den) (hc : 0 < cap) (ht : (∑ i, tickets i) = den)
    (hn : ∀ i : Fin 5, ∃ v : Vertex n, fromMask (masks i) v = true)
    (h : ∀ d ≤ n, (∑ q ∈ slice n d, profile masks tickets q) ≤ cap * (slice n d).card)
    {S : Type*} [Fintype S] (r : S → ℚ) (hr : Law r)
    (alg : S → Tree (TensorQuery n b) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T) (eps : ℚ)
    (heps : 0 ≤ eps) (hhalf : eps < 1 / 2)
    (hz : tensorAccept r alg (fun _ => false) ≤ eps)
    (hp : ∀ f : TensorTable n b, f ≠ (fun _ => false) → 1 - eps ≤ tensorAccept r alg f) :
    ((1 - 2 * eps) / (1 - eps)) * ((den : ℚ) / cap)^b ≤ (T : ℚ) := by
  let e := tensorAccept r alg (fun _ => false)
  let p : ℚ := ((cap : ℚ) / den)^b
  have hc' : (0 : ℚ) < cap := by exact_mod_cast hc
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  have hpos : 0 < p := pow_pos (div_pos hc' hd') _
  have he : e ≤ eps := hz
  have he₁ : 0 < 1 - e := by linarith
  have hep₁ : 0 < 1 - eps := by linarith
  let W := tensorWeight (n := n) (b := b) tickets den
  have hw := tensor_law (n := n) (b := b) tickets den hd ht
  have hl : 1 - eps ≤ ∑ w : TensorWitness n b, W w * tensorAccept r alg (tensorWorld masks w) := by
    calc
      _ = (∑ w : TensorWitness n b, W w) * (1 - eps) := by rw [hw.2, one_mul]
      _ = ∑ w : TensorWitness n b, W w * (1 - eps) := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (hp _ (tensor_positive masks hn w)) (hw.1 w)
  have hA : 1 - eps ≤ e + (1 - e) * ((T : ℚ) * p) := by
    apply hl.trans
    simpa only [e, tensorAccept, tensor_accept_zero r alg] using
      adaptive_average W hw (fun w => tensorEval (tensorWorld masks w)) p hpos.le
        (tensor_cap masks tickets den cap hd ht h) r hr alg T hT
  have hB : (1 - eps - e) / (1 - e) ≤ (T : ℚ) * p := by
    apply (div_le_iff₀ he₁).2
    nlinarith only [hA]
  have hC : (1 - 2 * eps) / (1 - eps) ≤ (1 - eps - e) / (1 - e) := by
    apply (div_le_div_iff₀ hep₁ he₁).2
    have hh := mul_nonneg heps (sub_nonneg.mpr he)
    nlinarith only [hh]
  have hD := (div_le_iff₀ hpos).2 (hC.trans hB)
  have hinv : p⁻¹ = ((den : ℚ) / cap)^b := by
    unfold p
    rw [← inv_pow, inv_div]
  rw [← hinv, ← div_eq_mul_inv]
  exact hD
end OrbitAction
