import BatchCore
import Mathlib.Data.Fintype.Option

set_option autoImplicit false
open scoped BigOperators
namespace BatchOR
open AdaptiveOR

variable {Q R K : Type*} [Zero R] [DecidableEq R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Any budget-`T` adaptive algorithm with false-positive probability at
most α and false-negative probability at most β yields a randomized batch
with no false positives and hit probability at least `1-β/(1-α)`. -/
theorem adaptive_to_batches {S : Type*} [Fintype S] (r : S → K) (hr : Law r)
    (t : S → Tree Q R) (T : Nat) (hT : ∀ s, (zeroPath (t s)).length ≤ T)
    (α β : K) (ha : α < 1) (hb : 0 ≤ β)
    (pos : (Q → R) → Prop)
    (hz : approval r t (fun _ => 0) ≤ α)
    (hp : ∀ f, pos f → 1-β ≤ approval r t f) :
    Law (conditionedMass r t) ∧ (∀ s, (zeroPath (t s)).length ≤ T) ∧
      ∀ f, pos f → 1-β/(1-α) ≤
        coverage (conditionedMass r t) (fun s => zeroPath (t s)) f := by
  let e := approval r t (fun _ => 0)
  have he : e ≤ α := hz
  have he' : e < 1 := he.trans_lt ha
  have hd : 0 < 1-e := sub_pos.mpr he'
  have hd' : 0 < 1-α := sub_pos.mpr ha
  refine ⟨conditioned_law r hr t he', hT, ?_⟩
  intro f hf
  let c := coverage (conditionedMass r t) (fun s => zeroPath (t s)) f
  have hmajor : approval r t f ≤ e + (1-e)*c := normalize_approval r hr t he' f
  have hh := (hp f hf).trans hmajor
  have h1 : 1-c ≤ β/(1-e) := (le_div_iff₀ hd).2 (by nlinarith only [hh])
  have h2 : β/(1-e) ≤ β/(1-α) := by
    apply (div_le_div_iff₀ hd hd').2
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) hb
  have h3 := h1.trans h2
  change 1-β/(1-α) ≤ c
  linarith

def mixMass {S : Type*} (α : K) (r : S → K) : Option S → K
  | none => α
  | some s => (1-α)*r s

def mixBatch {S : Type*} (qs : S → List Q) : Option S → Tree Q R
  | none => .done true
  | some s => batch (qs s)

theorem mix_law {S : Type*} [Fintype S] (α : K) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (r : S → K) (hr : Law r) : Law (mixMass α r) := by
  constructor
  · intro s
    cases s with
    | none => exact ha
    | some s => exact mul_nonneg (sub_nonneg.mpr ha') (hr.1 s)
  · simp [Fintype.sum_option, mixMass, ← Finset.mul_sum, hr.2]

theorem mix_budget {S : Type*} (qs : S → List Q) (T : Nat)
    (hT : ∀ s, (qs s).length ≤ T) (f : Q → R) (s : Option S) :
    runCost f (mixBatch qs s) ≤ T := by
  cases s with
  | none => exact Nat.zero_le _
  | some s => exact (batch_cost f (qs s)).trans (hT s)

theorem mix_zero_path_budget {S : Type*} (qs : S → List Q) (T : Nat)
    (hT : ∀ s, (qs s).length ≤ T) (s : Option S) :
    (zeroPath (mixBatch (R := R) qs s)).length ≤ T := by
  cases s with
  | none => exact Nat.zero_le _
  | some s => simpa [mixBatch, batch_zero_path] using hT s

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mix_approval {S : Type*} [Fintype S] (α : K) (r : S → K)
    (qs : S → List Q) (f : Q → R) :
    approval (mixMass α r) (mixBatch qs) f = α + (1-α)*coverage r qs f := by
  simp only [approval, Fintype.sum_option, mixMass, mixBatch, run, bitWeight, ite_true, mul_one,
    batch_run, coverage, Finset.mul_sum, mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mix_false_positive {S : Type*} [Fintype S] (α : K) (r : S → K)
    (qs : S → List Q) : approval (mixMass α r) (mixBatch qs) (fun _ => (0 : R)) = α := by
  simp [mix_approval, coverage, zero_not_seen, bitWeight]

/-- Converse, converting the batch to a tree with the given false-positive
probability. Every transcript, not only the zero transcript, stays within T. -/
theorem batches_to_adaptive {S : Type*} [Fintype S] (r : S → K) (hr : Law r)
    (qs : S → List Q) (T : Nat) (hT : ∀ s, (qs s).length ≤ T)
    (α β : K) (ha0 : 0 ≤ α) (ha : α < 1) (pos : (Q → R) → Prop)
    (hp : ∀ f, pos f → 1-β/(1-α) ≤ coverage r qs f) :
    Law (mixMass α r) ∧
    (∀ (f : Q → R) (s : Option S), runCost f (mixBatch qs s) ≤ T) ∧
    (∀ s, (zeroPath (mixBatch (R := R) qs s)).length ≤ T) ∧
    approval (mixMass α r) (mixBatch qs) (fun _ => (0 : R)) = α ∧
    ∀ f, pos f → 1-β ≤ approval (mixMass α r) (mixBatch qs) f := by
  refine ⟨mix_law α ha0 ha.le r hr, mix_budget qs T hT, mix_zero_path_budget qs T hT,
    mix_false_positive α r qs, ?_⟩
  intro f hf
  let c := coverage r qs f
  have hd : 0 < 1-α := sub_pos.mpr ha
  have hh : 1-c ≤ β/(1-α) := by have hc := hp f hf; change 1-β/(1-α) ≤ c at hc; linarith
  have h := (le_div_iff₀ hd).1 hh
  rw [mix_approval]
  change 1-β ≤ α+(1-α)*c
  nlinarith only [h]

/-- In particular, symmetric error ε corresponds exactly to one-sided
worst-case coverage requirement `(1-2ε)/(1-ε)`. -/
theorem symmetric_requirement (ε : K) (he : ε < 1) :
    1-ε/(1-ε) = (1-2*ε)/(1-ε) := by
  have h := (sub_pos.mpr he).ne'
  field_simp [h]
  ring

/-- Replacing each seed by a fixed batch, plus an optional immediate
accept, preserves the actual false-positive probability and weakly increases
acceptance on every oracle. -/
theorem batch_normal_form {S : Type*} [Fintype S] (r : S → K) (hr : Law r)
    (t : S → Tree Q R) (T : Nat) (hT : ∀ s, (zeroPath (t s)).length ≤ T)
    (he : approval r t (fun _ => 0) < 1) :
    let e := approval r t (fun _ => 0)
    let m := mixMass e (conditionedMass r t)
    let b := mixBatch (R := R) (fun s => zeroPath (t s))
    Law m ∧ (∀ f s, runCost f (b s) ≤ T) ∧
      approval m b (fun _ => 0) = e ∧
      ∀ f, approval r t f ≤ approval m b f := by
  let e := approval r t (fun _ => 0)
  let qs (s : S) := zeroPath (t s)
  have h0 : 0 ≤ e := Finset.sum_nonneg fun s _ => mul_nonneg (hr.1 s) (bit_nonneg _)
  change Law (mixMass e (conditionedMass r t)) ∧
    (∀ (f : Q → R) (s : Option S), runCost f (mixBatch qs s) ≤ T) ∧
      approval (mixMass e (conditionedMass r t)) (mixBatch qs) (fun _ => 0) = e ∧
      ∀ f, approval r t f ≤ approval (mixMass e (conditionedMass r t)) (mixBatch qs) f
  refine ⟨mix_law e h0 he.le _ (conditioned_law r hr t he),
    mix_budget qs T hT, mix_false_positive e _ qs, ?_⟩
  intro f
  rw [mix_approval]
  exact normalize_approval r hr t he f

theorem symmetric_point (p : K) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let ε := (1-p)/(2-p)
    0 ≤ ε ∧ ε ≤ 1/2 ∧ 1-ε/(1-ε) = p := by
  let ε := (1-p)/(2-p)
  have hden : 0 < 2-p := by linarith
  have h0 : 0 ≤ ε := div_nonneg (sub_nonneg.mpr hp') hden.le
  have hhalf : ε ≤ 1/2 := (div_le_iff₀ hden).2 (by linarith)
  have hden' : 0 < 1-ε := by linarith
  have hε : ε * (2-p) = 1-p := (div_mul_cancel₀ (1-p) hden.ne')
  change 0 ≤ ε ∧ ε ≤ 1/2 ∧ 1-ε/(1-ε) = p
  refine ⟨h0, hhalf, ?_⟩
  have h : ε / (1-ε) = 1-p := (div_eq_iff hden'.ne').2 (by nlinarith only [hε])
  rw [h]
  ring

end BatchOR

#print axioms BatchOR.no_hit_same_run
#print axioms BatchOR.batch_run
#print axioms BatchOR.batch_cost
#print axioms BatchOR.seed_majorization
#print axioms BatchOR.conditioned_law
#print axioms BatchOR.normalize_approval
#print axioms BatchOR.adaptive_to_batches
#print axioms BatchOR.mix_approval
#print axioms BatchOR.batches_to_adaptive
#print axioms BatchOR.symmetric_requirement
#print axioms BatchOR.batch_normal_form
#print axioms BatchOR.symmetric_point
