import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators

namespace AdaptiveOR

/-- An adaptive deterministic query tree. A distribution over these trees is the
randomized model, with all its random choices sampled in the seed. -/
inductive Tree (Q R : Type*) : Type _
  | done (answer : Bool)
  | ask (q : Q) (next : R → Tree Q R)

variable {Q R K : Type*} [Zero R] [DecidableEq R]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def run (oracle : Q → R) : Tree Q R → Bool
  | .done b => b
  | .ask q next => run oracle (next (oracle q))

def zeroPath : Tree Q R → List Q
  | .done _ => []
  | .ask q next => q :: zeroPath (next 0)

def bitWeight (b : Bool) : K := if b then 1 else 0

def hitWeight (r : R) : K := if r = 0 then 0 else 1

theorem bit_nonneg (b : Bool) : 0 ≤ (bitWeight b : K) := by cases b <;> simp [bitWeight]
theorem bit_le_one (b : Bool) : (bitWeight b : K) ≤ 1 := by cases b <;> simp [bitWeight]

theorem hit_nonneg (r : R) : 0 ≤ (hitWeight r : K) := by
  unfold hitWeight
  split <;> simp

def pathWeight (oracle : Q → R) (l : List Q) : K :=
  (l.map fun q => hitWeight (oracle q)).sum

private theorem path_nonneg (oracle : Q → R) (l : List Q) :
    0 ≤ (pathWeight oracle l : K) := by
  induction l with
  | nil => simp [pathWeight]
  | cons q l ih =>
    exact add_nonneg (hit_nonneg (oracle q)) ih

/-- If the zero transcript rejects, acceptance requires a hit on its query path. -/
theorem reject_path (tree : Tree Q R) (oracle : Q → R)
    (hz : run (fun _ => 0) tree = false) :
    (bitWeight (run oracle tree) : K) ≤ pathWeight oracle (zeroPath tree) := by
  induction tree with
  | done b =>
    change b = false at hz
    subst b
    simp [run, zeroPath, bitWeight, pathWeight]
  | ask q next ih =>
    change run (fun _ => 0) (next 0) = false at hz
    by_cases hq : oracle q = 0
    · simpa [run, zeroPath, pathWeight, hq, hitWeight] using ih 0 hz
    · have hn := path_nonneg (K := K) oracle (zeroPath (next 0))
      calc
        _ ≤ (1 : K) := bit_le_one _
        _ ≤ _ := by
          change (1 : K) ≤ hitWeight (oracle q) + pathWeight oracle (zeroPath (next 0))
          simpa [hitWeight, hq] using (le_add_of_nonneg_right hn : (1 : K) ≤ 1 + _)

def Law {ι : Type*} [Fintype ι] (w : ι → K) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1

/-- Query-specific weighted hit bound implies a list bound, with no independence
assumption on what the oracle returns at different queries. -/
theorem path_average {W : Type*} [Fintype W] (w : W → K) (oracle : W → Q → R)
    (cap : K) (hc : ∀ q, (∑ x, w x * hitWeight (oracle x q)) ≤ cap) (l : List Q) :
    (∑ x, w x * pathWeight (oracle x) l) ≤ (l.length : K) * cap := by
  induction l with
  | nil => simp [pathWeight]
  | cons q l ih =>
    simp only [pathWeight, List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (hc q) ih |>.trans_eq (add_comm _ _)

def approval {S : Type*} [Fintype S] (r : S → K) (tree : S → Tree Q R) (oracle : Q → R) : K :=
  ∑ s, r s * bitWeight (run oracle (tree s))

/-- A weighted union bound along the all-zero transcript for each seed. No
restrictions are made on the branches after a nonzero reply. -/
theorem adaptive_average {W S : Type*} [Fintype W] [Fintype S]
    (w : W → K) (hw : Law w) (oracle : W → Q → R) (p : K) (hp : 0 ≤ p)
    (hc : ∀ q, (∑ x, w x * hitWeight (oracle x q)) ≤ p)
    (r : S → K) (hr : Law r) (tree : S → Tree Q R) (T : Nat)
    (hT : ∀ s, (zeroPath (tree s)).length ≤ T) :
    let e := approval r tree (fun _ => 0)
    (∑ x, w x * approval r tree (oracle x)) ≤ e + (1 - e) * ((T : K) * p) := by
  let z : S → K := fun s => bitWeight (run (fun _ => 0) (tree s))
  let c : K := (T : K) * p
  have hseed (s : S) :
      (∑ x, w x * bitWeight (run (oracle x) (tree s))) ≤ z s + (1 - z s) * c := by
    cases h : run (fun _ => 0) (tree s) with
    | false =>
      have hlen : ((zeroPath (tree s)).length : K) ≤ T := by exact_mod_cast hT s
      have havg := (path_average w oracle p hc (zeroPath (tree s))).trans
        (mul_le_mul_of_nonneg_right hlen hp)
      simp only [z, h, bitWeight, Bool.false_eq_true, ite_false, zero_add, sub_zero, one_mul, c]
      exact (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (reject_path (tree s) (oracle x) h) (hw.1 x))).trans havg
    | true =>
      have hmax : (∑ x, w x * bitWeight (run (oracle x) (tree s))) ≤ 1 := by
        simpa only [mul_one, hw.2] using
          (Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset W)) =>
            mul_le_mul_of_nonneg_left (bit_le_one (K := K) (run (oracle x) (tree s))) (hw.1 x)))
      simpa [z, h, bitWeight] using hmax
  change (∑ x, w x * approval r tree (oracle x)) ≤ (∑ s, r s * z s) + (1 - ∑ s, r s * z s) * c
  have hswap : (∑ x, w x * approval r tree (oracle x)) =
      ∑ s, r s * ∑ x, w x * bitWeight (run (oracle x) (tree s)) := by
    simp only [approval, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hswap]
  calc
    _ ≤ ∑ s, r s * (z s + (1 - z s) * c) :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hseed s) (hr.1 s))
    _ = ∑ s, (r s * z s + (r s - r s * z s) * c) := by
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hr.2]

end AdaptiveOR
