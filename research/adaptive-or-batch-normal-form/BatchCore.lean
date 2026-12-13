import AdaptiveCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open scoped BigOperators
namespace BatchOR
open AdaptiveOR

variable {Q R K : Type*} [Zero R] [DecidableEq R]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def seen (f : Q → R) (qs : List Q) : Bool := qs.any (fun q => decide (f q ≠ 0))

omit [DecidableEq R] in
def runCost (f : Q → R) : Tree Q R → Nat
  | .done _ => 0
  | .ask q next => 1 + runCost f (next (f q))

def batch : List Q → Tree Q R
  | [] => .done false
  | q :: qs => .ask q (fun x => if x = 0 then batch qs else .done true)

theorem batch_zero_path (qs : List Q) : zeroPath (batch (R := R) qs) = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [batch, zeroPath, ih]

theorem zero_not_seen (qs : List Q) : seen (R := R) (fun _ => 0) qs = false := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (decide ((0 : R) ≠ 0) || seen (fun _ => 0) qs) = false
    simp [ih]

theorem batch_run (f : Q → R) (qs : List Q) : run f (batch qs) = seen f qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change run f (if f q = 0 then batch qs else .done true) =
      (decide (f q ≠ 0) || seen f qs)
    by_cases h : f q = 0 <;> simp [h, ih, run]

theorem batch_cost (f : Q → R) (qs : List Q) : runCost f (batch qs) ≤ qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change 1 + runCost f (if f q = 0 then batch qs else .done true) ≤ qs.length + 1
    by_cases h : f q = 0
    · simp only [h, ite_true]
      omega
    · simp [h, runCost]

theorem no_hit_same_run (f : Q → R) (t : Tree Q R) (h : seen f (zeroPath t) = false) :
    run f t = run (fun _ => 0) t := by
  induction t with
  | done b => rfl
  | ask q k ih =>
    change (decide (f q ≠ 0) || seen f (zeroPath (k 0))) = false at h
    obtain ⟨hq, htail⟩ := Bool.or_eq_false_iff.mp h
    have hzero : f q = 0 := by simpa using hq
    simpa [run, hzero] using ih 0 htail

theorem seed_majorization (f : Q → R) (t : Tree Q R) :
    (bitWeight (run f t) : K) ≤ bitWeight (run (fun _ => 0) t) +
      (1 - bitWeight (run (fun _ => 0) t)) * bitWeight (seen f (zeroPath t)) := by
  cases hz : run (fun _ => 0) t with
  | true => simpa [hz, bitWeight] using (bit_le_one (K := K) (run f t))
  | false =>
    cases ht : seen f (zeroPath t) with
    | true => simpa [hz, ht, bitWeight] using (bit_le_one (K := K) (run f t))
    | false =>
      have hh := (no_hit_same_run f t ht).trans hz
      simp [hh, bitWeight]

def coverage {S : Type*} [Fintype S] (r : S → K) (qs : S → List Q) (f : Q → R) : K :=
  ∑ s, r s * bitWeight (seen f (qs s))

theorem coverage_nonneg {S : Type*} [Fintype S] (r : S → K) (hr : Law r)
    (qs : S → List Q) (f : Q → R) : 0 ≤ coverage r qs f :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hr.1 s) (bit_nonneg _)

theorem coverage_le_one {S : Type*} [Fintype S] (r : S → K) (hr : Law r)
    (qs : S → List Q) (f : Q → R) : coverage r qs f ≤ 1 := by
  calc
    _ ≤ ∑ s, r s * 1 := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (bit_le_one _) (hr.1 s)
    _ = _ := by simpa using hr.2

def rejectedMass {S : Type*} [Fintype S] (r : S → K) (t : S → Tree Q R) (s : S) : K :=
  r s * (1 - bitWeight (run (fun _ => 0) (t s)))
def conditionedMass {S : Type*} [Fintype S] (r : S → K) (t : S → Tree Q R) (s : S) : K :=
  rejectedMass r t s / (1 - approval r t (fun _ => 0))

omit [DecidableEq R] [IsStrictOrderedRing K] in
theorem rejected_mass_sum {S : Type*} [Fintype S] (r : S → K) (hr : Law r)
    (t : S → Tree Q R) : (∑ s, rejectedMass r t s) = 1 - approval r t (fun _ => 0) := by
  simp only [rejectedMass, approval, mul_sub, mul_one, Finset.sum_sub_distrib, hr.2]

omit [DecidableEq R] in
theorem conditioned_law {S : Type*} [Fintype S] (r : S → K) (hr : Law r)
    (t : S → Tree Q R) (he : approval r t (fun _ => 0) < 1) :
    Law (conditionedMass r t) := by
  have hd := sub_pos.mpr he
  constructor
  · intro s
    exact div_nonneg (mul_nonneg (hr.1 s) (sub_nonneg.mpr (bit_le_one _))) hd.le
  · unfold conditionedMass
    simp [← Finset.sum_div, rejected_mass_sum r hr t, hd.ne']

theorem normalize_approval {S : Type*} [Fintype S] (r : S → K) (hr : Law r)
    (t : S → Tree Q R) (he : approval r t (fun _ => 0) < 1) (f : Q → R) :
    let e := approval r t (fun _ => 0)
    approval r t f ≤ e + (1-e) * coverage (conditionedMass r t) (fun s => zeroPath (t s)) f := by
  let e := approval r t (fun _ => 0)
  have hd : 0 < 1-e := sub_pos.mpr he
  change approval r t f ≤ e + (1-e) * coverage (conditionedMass r t) _ f
  have hx (s : S) :
      (1-e) * conditionedMass r t s = rejectedMass r t s := by
    change (1-e) * (rejectedMass r t s / (1-e)) = _
    field_simp [hd.ne']
  calc
    _ ≤ ∑ s, (r s * bitWeight (run (fun _ => 0) (t s)) +
         rejectedMass r t s * bitWeight (seen f (zeroPath (t s)))) := by
      apply Finset.sum_le_sum
      intro s _
      have hp := mul_le_mul_of_nonneg_left (seed_majorization (K := K) f (t s)) (hr.1 s)
      simpa only [mul_add, ← mul_assoc, rejectedMass] using hp
    _ = _ := by
      simp only [Finset.sum_add_distrib, coverage, Finset.mul_sum, ← mul_assoc, hx]
      rfl

end BatchOR
