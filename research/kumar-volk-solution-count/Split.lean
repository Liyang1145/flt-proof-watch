import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

set_option warningAsError true

namespace KumarVolk

open scoped BigOperators

abbrev Idx (k : ℕ) := Fin k ⊕ Bool

def anchor {k : ℕ} : Idx k := Sum.inr false

def tail {k : ℕ} : Idx k := Sum.inr true

abbrev Root (k : ℕ) := {z : ℂ // z ^ (k + 1) = 1}

abbrev Prefix (k : ℕ) := Fin k → Root k

def fiberValue {k : ℕ} (u : Prefix k) : ℂ :=
  -(∑ i, (u i : ℂ)) - 1

abbrev Last {k : ℕ} (u : Prefix k) := {z : ℂ // z ^ (k + 2) = fiberValue u}

def Normalized (k : ℕ) (x : Idx k → ℂ) : Prop :=
  (∑ i, x i ^ (k + 2)) = 0 ∧
    x anchor = 1 ∧
    (∀ i : Fin k, x (Sum.inl i) ^ (k + 1) = 1)

private theorem sum_powers_eq {k : ℕ} (x : Idx k → ℂ)
    (ha : x anchor = 1) (hp : ∀ i : Fin k, x (Sum.inl i) ^ (k + 1) = 1) :
    ∑ i, x i ^ (k + 2) = (∑ i : Fin k, x (Sum.inl i)) + 1 + x tail ^ (k + 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have hsum : ∑ i : Fin k, x (Sum.inl i) ^ (k + 2) = ∑ i : Fin k, x (Sum.inl i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, hp i, one_mul]
  rw [hsum]
  change (∑ i : Fin k, x (Sum.inl i)) + (x tail ^ (k + 2) + x anchor ^ (k + 2)) = _
  rw [ha, one_pow]
  ac_rfl

private def encode {k : ℕ} (x : {x : Idx k → ℂ // Normalized k x}) :
    (u : Prefix k) × Last u := by
  let u : Prefix k := fun i => ⟨x.val (Sum.inl i), x.property.2.2 i⟩
  refine ⟨u, ⟨x.val tail, ?_⟩⟩
  have h := sum_powers_eq x.val x.property.2.1 x.property.2.2
  rw [x.property.1] at h
  dsimp [fiberValue, u]
  linear_combination -h

private def fromCoords {k : ℕ} (u : Prefix k) (z : ℂ) : Idx k → ℂ
  | .inl i => u i
  | .inr false => 1
  | .inr true => z

private def decode {k : ℕ} (w : (u : Prefix k) × Last u) :
    {x : Idx k → ℂ // Normalized k x} := by
  let y := fromCoords w.1 w.2.val
  have ha : y anchor = 1 := rfl
  have hp (i : Fin k) : y (Sum.inl i) ^ (k + 1) = 1 := (w.1 i).property
  refine ⟨y, ?_, ha, hp⟩
  rw [sum_powers_eq y ha hp]
  change (∑ i : Fin k, (w.1 i : ℂ)) + 1 + w.2.val ^ (k + 2) = 0
  rw [w.2.property]
  unfold fiberValue
  ring

/-- Disentangles the normalized solution from the final one-variable power equation. -/
def normalizedEquiv (k : ℕ) :
    {x : Idx k → ℂ // Normalized k x} ≃ ((u : Prefix k) × Last u) where
  toFun := encode
  invFun := decode
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      cases i
      · exact x.property.2.1.symm
      · rfl
  right_inv w := by
    rcases w with ⟨u, z⟩
    congr

#print axioms KumarVolk.normalizedEquiv
end KumarVolk
