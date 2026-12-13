import PairOR
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Card


/-!
# Adaptive linear queries for Boolean OR

The all-zero branch of any correct deterministic tree is a fixed list of rows detecting
every nonzero Boolean word. Conversely, such a list can be run with early stopping.
In particular, adaptivity cannot improve worst-case exact OR in this model.
-/

namespace PairOR

/-- An internal node chooses a row, then branches on its scalar answer. -/
inductive Tree (K V : Type*) where
  | leaf (b : Bool)
  | ask (row : V → K) (next : K → Tree K V)

namespace Tree

variable {K V : Type*} [Field K] [Fintype V]

/-- Scalar answer to the linear query with coefficients `a`. -/
def answer (a : V → K) (A : V → Bool) : K :=
  ∑ x, (if A x = true then (1 : K) else 0) * a x

@[simp] theorem answer_zero (a : V → K) : answer a (fun _ => false) = 0 := by
  simp [answer]

/-- Ordered list of query rows, preserving repeated queries. -/
def queries : Tree K V → (V → Bool) → List (V → K)
  | .leaf _, _ => []
  | .ask a next, A => a :: (next (answer a A)).queries A

/-- Decision at the reached leaf. -/
def output : Tree K V → (V → Bool) → Bool
  | .leaf b, _ => b
  | .ask a next, A => (next (answer a A)).output A

/-- Exact correctness for all Boolean inputs. -/
def Correct (T : Tree K V) : Prop :=
  ∀ A, T.output A = true ↔ ∃ x, A x = true

/-- Equal answers along just one execution force identical queries and output. -/
theorem replay (T : Tree K V) (A B : V → Bool)
    (h : ∀ a ∈ T.queries A, answer a B = answer a A) :
    T.queries B = T.queries A ∧ T.output B = T.output A := by
  induction T with
  | leaf b => exact ⟨rfl, rfl⟩
  | ask a next ih =>
    rw [queries] at h
    have ha := h a List.mem_cons_self
    obtain ⟨hq, hb⟩ := ih (answer a A) (fun b hm => h b (List.mem_cons_of_mem _ hm))
    rw [queries, queries, output, output, ha, hq, hb]
    exact ⟨rfl, rfl⟩

/-- An input in the common kernel follows the entire zero branch. -/
theorem replay_zero (T : Tree K V) (A : V → Bool)
    (h : ∀ a ∈ T.queries (fun _ => false), answer a A = 0) :
    T.queries A = T.queries (fun _ => false) ∧ T.output A = T.output (fun _ => false) :=
  T.replay _ _ (fun a hm => (h a hm).trans (answer_zero a).symm)

/-- The zero branch alone is an exact nonadaptive OR detector. -/
theorem zero_rows_detect (T : Tree K V) (hc : T.Correct) (A : V → Bool) :
    (∃ a ∈ T.queries (fun _ => false), answer a A ≠ 0) ↔ ∃ x, A x = true := by
  constructor
  · rintro ⟨a, _, ha⟩
    by_contra hn
    have hA : A = fun _ => false := funext fun x =>
      Bool.eq_false_iff.mpr fun hx => hn ⟨x, hx⟩
    exact ha (hA ▸ answer_zero a)
  · intro hA
    by_contra hn
    have hk : ∀ a ∈ T.queries (fun _ => false), answer a A = 0 := by
      intro a hm
      by_contra h
      exact hn ⟨a, hm, h⟩
    have hb := (T.replay_zero A hk).2.symm.trans ((hc A).mpr hA)
    obtain ⟨x, hx⟩ := (hc (fun _ => false)).mp hb
    exact Bool.false_ne_true hx

/-- Any small-family common-kernel theorem gives a bound on the actual zero path. -/
theorem zero_path_bound (T : Tree K V) (hc : T.Correct) (c : ℕ)
    (hk : ∀ {q : ℕ} (a : Fin q → V → K), q * c < Fintype.card V →
      ∃ A : V → Bool, (∃ x, A x = true) ∧ ∀ i, answer (a i) A = 0) :
    Fintype.card V ≤ (T.queries (fun _ => false)).length * c := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨A, hA, hzero⟩ := hk (T.queries (fun _ => false)).get h
  obtain ⟨a, hm, ha⟩ := (T.zero_rows_detect hc A).mpr hA
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  exact ha (hzero i)

variable [DecidableEq K]

/-- Run a fixed list of rows, stopping at the first nonzero answer. -/
def scan : List (V → K) → Tree K V
  | [] => .leaf false
  | a :: as => .ask a fun y => if y = 0 then scan as else .leaf true

theorem scan_output (rows : List (V → K)) (A : V → Bool) :
    (scan rows).output A = true ↔ ∃ a ∈ rows, answer a A ≠ 0 := by
  induction rows with
  | nil => simp [scan, output]
  | cons a as ih =>
    by_cases h : answer a A = 0
    · simp [scan, output, h, ih]
    · simp [scan, output, h]

theorem scan_length (rows : List (V → K)) (A : V → Bool) :
    ((scan rows).queries A).length ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    by_cases h : answer a A = 0
    · simp only [scan, queries, h, ite_true, List.length_cons]
      exact Nat.succ_le_succ ih
    · simp [scan, queries, h]

theorem scan_zero (rows : List (V → K)) :
    (scan rows).queries (fun _ => false) = rows := by
  induction rows with
  | nil => rfl
  | cons a as ih => simp [scan, queries, ih]

/-- Turn any finite family of detecting rows into a correct tree of matching cost. -/
theorem of_detector {q : ℕ} (a : Fin q → V → K)
    (ha : ∀ A : V → Bool, (∃ i, answer (a i) A ≠ 0) ↔ ∃ x, A x = true) :
    ∃ T : Tree K V, T.Correct ∧ (∀ A, (T.queries A).length ≤ q) ∧
      (T.queries (fun _ => false)).length = q := by
  refine ⟨scan (List.ofFn a), ?_, ?_, ?_⟩
  · intro A
    rw [scan_output, ← ha]
    simp [List.mem_ofFn]
  · intro A
    simpa only [List.length_ofFn] using scan_length (List.ofFn a) A
  · rw [scan_zero, List.length_ofFn]

end Tree
end PairOR


namespace PairOR.Tree

theorem prime_path_bound {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V]
    (T : Tree (ZMod p) V) (hc : T.Correct) :
    Fintype.card V ≤ (T.queries (fun _ => false)).length * (p - 1) :=
  T.zero_path_bound hc (p - 1) (fun a h => exists_boolean_kernel a h)

theorem three_path_bound {n : ℕ} (hn : 1 ≤ n)
    (T : Tree (ZMod 3) (Fin n → Bool)) (hc : T.Correct) :
    2 ^ (n - 1) ≤ (T.queries (fun _ => false)).length := by
  have h := T.prime_path_bound hc
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_succ 1)
  rw [← pow_succ, Nat.sub_add_cancel hn]
  exact h


end PairOR.Tree


namespace PairOR.Tree

/-- Exact threshold, including empty Boolean words and zero query budgets. -/
theorem prime_tree_iff {p q : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] :
    (∃ T : Tree (ZMod p) V, T.Correct ∧ ∀ A, (T.queries A).length ≤ q) ↔
      Fintype.card V ≤ q * (p - 1) := by
  constructor
  · rintro ⟨T, hc, hq⟩
    exact (T.prime_path_bound hc).trans (Nat.mul_le_mul_right _ (hq _))
  · intro h
    obtain ⟨a, ha⟩ := exists_or_measurements h
    obtain ⟨T, hc, hq, _⟩ := of_detector a ha
    exact ⟨T, hc, hq⟩


end PairOR.Tree


namespace PairOR.Tree

variable {K V : Type*} [Field K] [Fintype V]

/-- Every query made on a Boolean input belongs to the specified family. -/
def UsesOnly (T : Tree K V) (P : (V → K) → Prop) : Prop :=
  ∀ A, ∀ a ∈ T.queries A, P a

theorem scan_usesOnly [DecidableEq K] {P : (V → K) → Prop}
    (rows : List (V → K)) (h : ∀ a ∈ rows, P a) :
    (scan rows).UsesOnly P := by
  induction rows with
  | nil => simp [UsesOnly, scan, queries]
  | cons a as ih =>
    intro A b hb
    rw [scan, queries] at hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact h b List.mem_cons_self
    · by_cases ha : answer a A = 0
      · simp only [ha, ite_true] at hm
        exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) A b hm
      · simp [ha, queries] at hm

/-- The zero-branch reduction preserves arbitrary restrictions on legal rows. -/
theorem adaptive_iff_fixed (P : (V → K) → Prop) (q : ℕ) :
    (∃ T : Tree K V, T.Correct ∧ T.UsesOnly P ∧ ∀ A, (T.queries A).length ≤ q) ↔
    ∃ rows : List (V → K), rows.length ≤ q ∧ (∀ a ∈ rows, P a) ∧
      ∀ A, (∃ a ∈ rows, answer a A ≠ 0) ↔ ∃ x, A x = true := by
  classical
  constructor
  · rintro ⟨T, hc, hp, hq⟩
    exact ⟨_, hq (fun _ => false), hp _, T.zero_rows_detect hc⟩
  · rintro ⟨rows, hq, hp, hc⟩
    exact ⟨scan rows, fun A => (scan_output rows A).trans (hc A), scan_usesOnly rows hp,
      fun A => (scan_length rows A).trans hq⟩

/-- Coefficients of multilinear extension evaluation at a single field point. -/
def IsMLERow {n : ℕ} (a : (Fin n → Bool) → K) : Prop :=
  ∃ z : Fin n → K, a = fun x => ∏ i, if x i = true then z i else 1 - z i

/-- A family of MLE evaluation points realizes a legal decision tree. -/
theorem of_mle {n m q : ℕ} (z : Fin m → Fin n → K) (hm : m ≤ q)
    (hz : ∀ A : (Fin n → Bool) → Bool,
      (∃ t, (∑ x, (if A x = true then (1 : K) else 0) *
        (∏ i, if x i = true then z t i else 1 - z t i)) ≠ 0) ↔ ∃ x, A x = true) :
    ∃ T : Tree K (Fin n → Bool),
      T.Correct ∧ T.UsesOnly IsMLERow ∧ ∀ A, (T.queries A).length ≤ q := by
  let a : Fin m → (Fin n → Bool) → K :=
    fun t x => ∏ i, if x i = true then z t i else 1 - z t i
  apply (adaptive_iff_fixed IsMLERow q).mpr
  refine ⟨List.ofFn a, by simpa only [List.length_ofFn] using hm, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨z i, rfl⟩
  · intro A
    rw [← hz]
    simp [List.mem_ofFn, answer, a]

/-- Any matching fixed MLE witness gives the exact adaptive threshold over F₃. -/
theorem three_mle_iff_of_witness {n q : ℕ} (hn : 1 ≤ n)
    (h : ∃ z : Fin (2 ^ (n - 1)) → Fin n → ZMod 3, ∀ A : (Fin n → Bool) → Bool,
      (∃ t, (∑ x, (if A x = true then (1 : ZMod 3) else 0) *
        (∏ i, if x i = true then z t i else 1 - z t i)) ≠ 0) ↔ ∃ x, A x = true) :
    (∃ T : Tree (ZMod 3) (Fin n → Bool),
      T.Correct ∧ T.UsesOnly IsMLERow ∧ ∀ A, (T.queries A).length ≤ q) ↔
      2 ^ (n - 1) ≤ q := by
  constructor
  · rintro ⟨T, hc, _, hq⟩
    exact (T.three_path_bound hn hc).trans (hq _)
  · intro hq
    obtain ⟨z, hz⟩ := h
    exact of_mle z hq hz


end PairOR.Tree

namespace PairOR.Tree

/-- Exact worst-case cost, even for adaptive sequences of legal MLE evaluations. -/
theorem three_mle_iff {n q : ℕ} (hn : 1 ≤ n) :
    (∃ T : Tree (ZMod 3) (Fin n → Bool),
      T.Correct ∧ T.UsesOnly IsMLERow ∧ ∀ A, (T.queries A).length ≤ q) ↔
      2 ^ (n - 1) ≤ q :=
  three_mle_iff_of_witness hn (PairOR.three_edge_queries (ZMod 3) n (by decide) hn)

end PairOR.Tree
