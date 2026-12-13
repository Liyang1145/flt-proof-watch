import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators

namespace UniformMLE

abbrev Vertex (n : Nat) := Fin n → Bool
abbrev Point (F : Type*) (n : Nat) := Fin n → F
abbrev Table (F : Type*) (n : Nat) := Vertex n → F

variable {F : Type*} [Field F]

def coordinateWeight (u : F) (b : Bool) : F := if b then u else 1 - u

def interpolate {n : Nat} (f : Table F n) (p : Point F n) : F :=
  ∑ x : Vertex n, f x * ∏ i, coordinateWeight (p i) (x i)

def slice {n : Nat} (f : Table F (n+1)) (b : Bool) : Table F n :=
  fun x => f (Fin.cons b x)

def affine (u v t : F) : F := (1 - t) * u + t * v

theorem interpolate_succ {n : Nat} (f : Table F (n+1)) (t : F) (p : Point F n) :
    interpolate f (Fin.cons t p) = affine (interpolate (slice f false) p)
      (interpolate (slice f true) p) t := by
  unfold interpolate
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.univ_bool]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_singleton, coordinateWeight, Bool.false_eq_true, ite_false, ite_true,
    slice, affine, Finset.mul_sum]
  rw [add_comm]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro x _
    let w := ∏ i, coordinateWeight (p i) (x i)
    change f (Fin.cons false x) * ((1-t) * w) = (1-t) * (f (Fin.cons false x) * w)
    ring
  · apply Finset.sum_congr rfl
    intro x _
    let w := ∏ i, coordinateWeight (p i) (x i)
    change f (Fin.cons true x) * (t * w) = t * (f (Fin.cons true x) * w)
    ring

theorem interpolate_on_vertices {n : Nat} (f : Table F n) (x : Vertex n) :
    interpolate f (fun i => if x i then 1 else 0) = f x := by
  unfold interpolate
  classical
  rw [Finset.sum_eq_single x]
  · have hw (i : Fin n) : coordinateWeight ((if x i then 1 else 0) : F) (x i) = 1 := by
      cases x i <;> simp [coordinateWeight]
    simp [hw]
  · intro y _ hy
    have hn : ¬ ∀ i, x i = y i := fun h => hy (funext h).symm
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hz : coordinateWeight ((if x i then 1 else 0) : F) (y i) = 0 := by
      cases hx : x i <;> cases hy : y i <;> simp_all [coordinateWeight]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
  · simp

variable [Fintype F] [DecidableEq F]

def hit (a : F) : Nat := if a ≠ 0 then 1 else 0

def hits {n : Nat} (f : Table F n) : Nat :=
  ∑ p : Point F n, hit (interpolate f p)

omit [Fintype F] [DecidableEq F] in
private theorem affine_root_unique {u v x y : F} (h : u ≠ 0 ∨ v ≠ 0)
    (hx : affine u v x = 0) (hy : affine u v y = 0) : x = y := by
  have hmul : (x - y) * (v - u) = 0 := by
    calc
      _ = affine u v x - affine u v y := by unfold affine; ring
      _ = 0 := by rw [hx, hy, sub_self]
  rcases mul_eq_zero.mp hmul with he | he
  · exact sub_eq_zero.mp he
  · have hv : v = u := sub_eq_zero.mp he
    have same : affine u v x = u := by rw [hv]; unfold affine; ring
    have hu : u = 0 := same.symm.trans hx
    exact False.elim (h.elim (fun a => a hu) (fun b => b (hv.trans hu)))

theorem affine_hit_bound (u v : F) (h : u ≠ 0 ∨ v ≠ 0) :
    Fintype.card F - 1 ≤ ∑ t : F, hit (affine u v t) := by
  have hz : ((Finset.univ : Finset F).filter fun t => affine u v t = 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact affine_root_unique h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  let s : Finset F := Finset.univ.filter fun t => affine u v t ≠ 0
  have hc : sᶜ = ((Finset.univ : Finset F).filter fun t => affine u v t = 0) := by
    ext t
    simp [s]
  have he := Finset.card_add_card_compl s
  rw [hc] at he
  unfold hit
  rw [Finset.sum_boole]
  change Fintype.card F - 1 ≤ s.card
  omega

private theorem affine_slice_bound (u v : F) (b : Bool) :
    (Fintype.card F - 1) * hit (if b then v else u) ≤ ∑ t : F, hit (affine u v t) := by
  by_cases h : (if b then v else u) = 0
  · simp [hit, h]
  · have hn : u ≠ 0 ∨ v ≠ 0 := by cases b <;> simp_all
    simpa [hit, h] using affine_hit_bound u v hn

/-- The sharp support bound for a nonzero table, with no Boolean-output restriction. -/
theorem min_hits {n : Nat} (f : Table F n) (hf : ∃ x, f x ≠ 0) :
    (Fintype.card F - 1)^n ≤ hits f := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hf
    have hx' : f (default : Vertex 0) ≠ 0 := by
      rw [Subsingleton.elim (default : Vertex 0) x]
      exact hx
    have hEval : interpolate f (default : Point F 0) = f (default : Vertex 0) := by
      unfold interpolate
      rw [Fintype.sum_unique]
      simp
      exact congrArg f (Subsingleton.elim _ _)
    rw [hits, Fintype.sum_unique, hEval, pow_zero]
    unfold hit
    split
    · decide
    · contradiction
  | succ n ih =>
    obtain ⟨x,hx⟩ := hf
    let b := x 0
    have hs : ∃ y, slice f b y ≠ 0 := ⟨Fin.tail x, by simpa [slice,b] using hx⟩
    have hIH := ih (slice f b) hs
    have reindex : hits f = ∑ p : Point F n, ∑ t : F, hit (interpolate f (Fin.cons t p)) := by
      unfold hits
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => F)).sum_comp, Fintype.sum_prod_type_right]
      rfl
    calc
      _ = (Fintype.card F - 1) * ((Fintype.card F - 1)^n) := by rw [pow_succ, mul_comm]
      _ ≤ (Fintype.card F - 1) * hits (slice f b) := Nat.mul_le_mul_left _ hIH
      _ = ∑ p : Point F n, (Fintype.card F - 1) * hit (interpolate (slice f b) p) := by
        rw [hits, Finset.mul_sum]
      _ ≤ hits f := by
        rw [reindex]
        apply Finset.sum_le_sum
        intro p _
        simp only [interpolate_succ]
        cases hb : b <;>
          simpa [hb] using affine_slice_bound (interpolate (slice f false) p)
            (interpolate (slice f true) p) b

end UniformMLE
