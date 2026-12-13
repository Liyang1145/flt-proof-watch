import AdaptiveExtension

/-!
# Families of multilinear OR queries

The two families used in an overlapping cover need not detect OR separately.
It suffices that their common zero answers force the table to vanish.
-/

namespace PairOR

variable {K : Type} [Field K] {n q r : ℕ}

/-- A fixed family of points detects exactly the nonempty Boolean tables. -/
def IsDetector (z : Fin q → Fin n → K) : Prop :=
  ∀ A : (Fin n → Bool) → Bool, (∃ i, interpolate (z i) A ≠ 0) ↔ ∃ x, A x = true

/-- There are no false positives: any query vanishes on the empty table. -/
theorem isDetector_iff (z : Fin q → Fin n → K) :
    IsDetector z ↔ ∀ A, (∀ i, interpolate (z i) A = 0) → ∀ x, A x = false := by
  constructor
  · intro hz A hzero x
    apply Bool.eq_false_iff.mpr
    intro hx
    obtain ⟨i, hi⟩ := (hz A).mpr ⟨x, hx⟩
    exact hi (hzero i)
  · intro hk A
    constructor
    · rintro ⟨i, hi⟩
      by_contra! h
      simp [interpolate, h] at hi
    · rintro ⟨x, hx⟩
      by_contra! h
      exact Bool.false_ne_true ((hk A h x).symm.trans hx)

/-- Concatenate two families whose joint Boolean kernel is trivial. -/
theorem isDetector_append (z : Fin q → Fin n → K) (w : Fin r → Fin n → K)
    (h : ∀ A, (∀ i, interpolate (z i) A = 0) → (∀ j, interpolate (w j) A = 0) →
      ∀ x, A x = false) : IsDetector (Fin.append z w) := by
  apply (isDetector_iff _).mpr
  intro A hz
  exact h A (fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd r i))
    (fun j => by simpa only [Fin.append_right] using hz (Fin.natAdd q j))

/-- Pad a detector to a larger budget with evaluations at the origin. -/
theorem IsDetector.weaken {z : Fin q → Fin n → K} (hz : IsDetector z) (hle : q ≤ r) :
    ∃ w : Fin r → Fin n → K, IsDetector w := by
  let e := Fin.castLEEmb hle
  refine ⟨Function.extend e z 0, (isDetector_iff _).mpr ?_⟩
  intro A hw
  apply (isDetector_iff z).mp hz A
  intro i
  simpa only [e.injective.extend_apply] using hw (e i)

/-- A detector can be run as an early-stopping tree of legal MLE evaluations. -/
theorem IsDetector.tree {z : Fin q → Fin n → K} (hz : IsDetector z) (hle : q ≤ r) :
    ∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ r :=
  Tree.of_mle z hle hz

variable {p d : ℕ} [Fact p.Prime] [Fintype K]

/-- Even an adaptive tree using arbitrary linear rows pays the full dimension
budget on its all-zero branch, hence also in its worst case. -/
theorem Tree.or_budget (hcard : Fintype.card K = p ^ d) (T : Tree K (Fin n → Bool))
    (hc : T.Correct) (hq : ∀ A, (T.queries A).length ≤ q) :
    2 ^ n ≤ q * d * (p - 1) := by
  have h := T.extension_card_path_bound hcard hc
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hq _)))

/-- The same lower bound holds for every fixed MLE detector. -/
theorem IsDetector.budget (hcard : Fintype.card K = p ^ d)
    {z : Fin q → Fin n → K} (hz : IsDetector z) : 2 ^ n ≤ q * d * (p - 1) := by
  obtain ⟨T, hc, _, hq⟩ := hz.tree le_rfl
  exact T.or_budget hcard hc hq

end PairOR
