import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped BigOperators

namespace RandomOR3

abbrev Table := Fin 256
abbrev Query := Fin 27
abbrev Vertex := Fin 8

def digit (q : Query) (i : Fin 3) : Nat := (q.val / 3 ^ i.val) % 3

def face (q : Query) (x : Vertex) : Bool :=
  let good := fun i : Fin 3 => digit q i == 2 || digit q i == (if x.val.testBit i.val then 1 else 0)
  good 0 && good 1 && good 2

def dim (q : Query) : Nat :=
  (if digit q 0 = 2 then 1 else 0) + (if digit q 1 = 2 then 1 else 0) +
  (if digit q 2 = 2 then 1 else 0)

def count (f : Table) (q : Query) : Nat :=
  ∑ x : Vertex, if f.val.testBit x.val && face q x then 1 else 0

def hit (f : Table) (q : Query) : Nat :=
  if count f q % 3 = 0 then 0 else 1

def ticket (q : Query) : Nat :=
  match dim q with
  | 1 => 4
  | 2 => 5
  | 3 => 21
  | _ => 0

-- All singletons; the orbit of a triple with two edges; complements of antipodal pairs.
def singletons : List Nat := [1,2,4,8,16,32,64,128]
def triples : List Nat := [7,11,13,14,19,21,35,42,49,50,69,76,81,84,112,138,140,162,168,176,196,200,208,224]
def holes : List Nat := [126,189,219,231]

def witness (f : Table) : Nat :=
  if singletons.contains f.val then 48
  else if triples.contains f.val then 12
  else if holes.contains f.val then 30
  else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem tickets_total : (∑ q : Query, ticket q) = 99 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem tickets_cover : ∀ f : Table, f ≠ 0 → 48 ≤ ∑ q : Query, ticket q * hit f q := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem witnesses_total : (∑ f : Table, witness f) = 792 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem witnesses_cap : ∀ q : Query, (∑ f : Table, witness f * hit f q) ≤ 384 := by
  decide +kernel


section Minimax

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A probability distribution on the one legal query, sampled before the response. -/
def Law (d : Query → K) : Prop := (∀ q, 0 ≤ d q) ∧ (∑ q, d q) = 1

def score (d : Query → K) (f : Table) : K := ∑ q, d q * (hit f q : K)

def strategy (q : Query) : K := (ticket q : K) / 99

theorem strategy_law : Law (strategy : Query → K) := by
  constructor
  · intro q
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · unfold strategy
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, tickets_total]
    norm_num

theorem strategy_guarantee {f : Table} (hf : f ≠ 0) :
    16 / 33 ≤ score (strategy : Query → K) f := by
  have h : (48 : K) ≤ ∑ q : Query, (ticket q : K) * (hit f q : K) := by
    exact_mod_cast tickets_cover f hf
  have hscore : score (strategy : Query → K) f =
      (∑ q : Query, (ticket q : K) * (hit f q : K)) / 99 := by
    unfold score strategy
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hscore]
  calc
    16 / (33 : K) = 48 / 99 := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)

private theorem witness_zero : witness 0 = 0 := by decide

/-- The same dual certificate bounds nonnormalized, nonnegative query weights. -/
private theorem no_better_mass (d : Query → K) (hd : ∀ q, 0 ≤ d q) (c : K)
    (hc : ∀ f : Table, f ≠ 0 → c ≤ score d f) :
    c ≤ (16 / 33) * ∑ q, d q := by
  have htotal : (∑ f : Table, (witness f : K)) = 792 := by
    rw [← Nat.cast_sum, witnesses_total]
    norm_num
  have hcap (q : Query) : (∑ f : Table, (witness f : K) * (hit f q : K)) ≤ 384 := by
    exact_mod_cast witnesses_cap q
  have hlow : (792 : K) * c ≤ ∑ f : Table, (witness f : K) * score d f := by
    rw [← htotal, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro f _
    by_cases hf : f = 0
    · simp [hf, witness_zero]
    · exact mul_le_mul_of_nonneg_left (hc f hf) (Nat.cast_nonneg _)
  have hswap : (∑ f : Table, (witness f : K) * score d f) =
      ∑ q : Query, d q * (∑ f : Table, (witness f : K) * (hit f q : K)) := by
    simp only [score, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro f _
    ring
  have hu : (∑ f : Table, (witness f : K) * score d f) ≤ (∑ q, d q) * 384 := by
    rw [hswap, Finset.sum_mul]
    exact Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hcap q) (hd q))
  calc
    c = ((792 : K) * c) / 792 := by ring
    _ ≤ ((∑ q, d q) * 384) / 792 :=
      div_le_div_of_nonneg_right (hlow.trans hu) (by norm_num)
    _ = (16 / 33) * ∑ q, d q := by ring

/-- An adversarial distribution, certified against every (not just symmetric) query. -/
theorem no_better (d : Query → K) (hd : Law d) (c : K)
    (hc : ∀ f : Table, f ≠ 0 → c ≤ score d f) : c ≤ 16 / 33 := by
  simpa [hd.2] using no_better_mass d hd.1 c hc

theorem optimum :
    IsGreatest {c : K | ∃ d : Query → K, Law d ∧ ∀ f : Table, f ≠ 0 → c ≤ score d f}
      (16 / 33) := by
  exact ⟨⟨strategy, strategy_law, fun _ hf => strategy_guarantee hf⟩,
    fun _ ⟨d, hd, hc⟩ => no_better d hd _ hc⟩

end Minimax

/-- Standard tensor-product evaluation of the unique multilinear interpolant. -/
def eval (f : Table) (q : Query) : ZMod 3 :=
  ∑ x : Vertex, if f.val.testBit x.val then
    ∏ i : Fin 3, (if x.val.testBit i.val then (digit q i : ZMod 3) else 1 - (digit q i : ZMod 3))
  else 0

private theorem vertex_eval : ∀ (q : Query) (x : Vertex),
    (∏ i : Fin 3, (if x.val.testBit i.val then (digit q i : ZMod 3) else 1 - (digit q i : ZMod 3))) =
    if face q x then (2 : ZMod 3) ^ dim q else 0 := by decide +kernel

theorem eval_eq (f : Table) (q : Query) :
    eval f q = (2 : ZMod 3) ^ dim q * (count f q : ZMod 3) := by
  unfold eval count
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [vertex_eval]
  cases e : f.val.testBit x.val <;> cases h : face q x <;> simp_all

theorem hit_iff (f : Table) (q : Query) : hit f q = 1 ↔ eval f q ≠ 0 := by
  rw [eval_eq, mul_ne_zero_iff_left (pow_ne_zero _ (by decide : (2 : ZMod 3) ≠ 0))]
  rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  unfold hit
  split <;> simp_all

def decodeTable (f : Table) : Vertex → Bool := fun x => f.val.testBit x.val

def decodeQuery (q : Query) : Fin 3 → ZMod 3 := fun i => digit q i

private theorem recover_query (q : Query) :
    digit q 0 + 3 * digit q 1 + 9 * digit q 2 = q.val := by
  fin_cases q <;> decide

theorem decodeQuery_bijective : Function.Bijective decodeQuery := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, ?_⟩
  · intro a b h
    have each (i : Fin 3) : digit a i = digit b i := by
      have hi := congrArg (fun t : Fin 3 → ZMod 3 => (t i).val) h
      unfold decodeQuery at hi
      simp only [ZMod.val_natCast, digit, Nat.mod_mod] at hi ⊢
      exact hi
    apply Fin.ext
    rw [← recover_query a, ← recover_query b, each 0, each 1, each 2]
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    rfl

theorem decodeTable_bijective : Function.Bijective decodeTable := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, ?_⟩
  · intro a b h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < 8
    · exact congrFun h ⟨n, hn⟩
    · rw [Nat.testBit_eq_false_of_lt, Nat.testBit_eq_false_of_lt]
      all_goals
        calc
          _ < 2 ^ 8 := by exact Fin.isLt _
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    rfl

theorem eval_zero (q : Query) : eval 0 q = 0 := by simp [eval]

theorem hit_eq (f : Table) (q : Query) : hit f q = if eval f q ≠ 0 then 1 else 0 := by
  by_cases h : eval f q ≠ 0
  · simpa [h] using (hit_iff f q).2 h
  · have hn : hit f q ≠ 1 := fun he => h ((hit_iff f q).1 he)
    unfold hit at *
    split <;> simp_all

section Protocol

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One query and arbitrary randomized postprocessing. Any no-query branch can be
represented by sampling a query and ignoring its response. -/
def acceptance (d : Query → K) (a : Query → ZMod 3 → K) (f : Table) : K :=
  ∑ q, d q * a q (eval f q)

def Valid (d : Query → K) (a : Query → ZMod 3 → K) : Prop :=
  Law d ∧ (∀ q y, 0 ≤ a q y ∧ a q y ≤ 1) ∧ acceptance d a 0 = 0

private theorem acceptance_le_score (d : Query → K) (a : Query → ZMod 3 → K)
    (h : Valid d a) (f : Table) : acceptance d a f ≤ score d f := by
  have hz (q : Query) : d q * a q 0 = 0 := by
    have ha := h.2.2
    simp only [acceptance, eval_zero] at ha
    have hh := Finset.single_le_sum (f := fun r : Query => d r * a r 0)
      (fun r _ => mul_nonneg (h.1.1 r) (h.2.1 r 0).1) (Finset.mem_univ q)
    exact le_antisymm (hh.trans_eq ha) (mul_nonneg (h.1.1 q) (h.2.1 q 0).1)
  unfold acceptance score
  apply Finset.sum_le_sum
  intro q _
  rw [hit_eq]
  by_cases hq : eval f q ≠ 0
  · simpa [hq] using mul_le_mul_of_nonneg_left (h.2.1 q (eval f q)).2 (h.1.1 q)
  · have h0 : eval f q = 0 := not_ne_iff.mp hq
    simp [h0, hz]

def reportNonzero (_q : Query) (y : ZMod 3) : K := if y ≠ 0 then 1 else 0

theorem strategy_valid : Valid (strategy : Query → K) reportNonzero := by
  refine ⟨strategy_law, ?_, ?_⟩
  · intro _ y
    unfold reportNonzero
    split <;> norm_num
  · simp [acceptance, eval_zero, reportNonzero]

theorem exact_one_query :
    IsGreatest {c : K | ∃ (d : Query → K) (a : Query → ZMod 3 → K),
      Valid d a ∧ ∀ f : Table, f ≠ 0 → c ≤ acceptance d a f} (16 / 33) := by
  refine ⟨⟨strategy, reportNonzero, strategy_valid, ?_⟩, ?_⟩
  · intro f hf
    have he : acceptance strategy reportNonzero f = score (strategy : Query → K) f := by
      unfold acceptance score reportNonzero
      apply Finset.sum_congr rfl
      intro q _
      rw [hit_eq]
      split <;> simp
    rw [he]
    exact strategy_guarantee hf
  · rintro c ⟨d, a, hd, hc⟩
    exact no_better d hd.1 c (fun f hf => (hc f hf).trans (acceptance_le_score d a hd f))

/-- A false-positive budget e gives exactly e + (1-e)*16/33 as the optimal
worst-case true-positive probability. The upper bound holds for any postprocessor. -/
theorem tradeoff_upper (d : Query → K) (a : Query → ZMod 3 → K)
    (hd : Law d) (ha : ∀ q y, 0 ≤ a q y ∧ a q y ≤ 1) (e c : K)
    (he : acceptance d a 0 ≤ e)
    (hc : ∀ f : Table, f ≠ 0 → c ≤ acceptance d a f) :
    c ≤ e + (1 - e) * (16 / 33) := by
  let e0 := acceptance d a 0
  let r : Query → K := fun q => d q * (1 - a q 0)
  have hr (q : Query) : 0 ≤ r q := mul_nonneg (hd.1 q) (sub_nonneg.mpr (ha q 0).2)
  have hr_sum : (∑ q, r q) = 1 - e0 := by
    simp only [r, mul_sub, mul_one, Finset.sum_sub_distrib, hd.2, e0, acceptance, eval_zero]
  have hdominates (f : Table) : acceptance d a f ≤ e0 + score r f := by
    simp only [e0, acceptance, eval_zero, score, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    rw [hit_eq]
    by_cases hq : eval f q ≠ 0
    · have hs : (if eval f q ≠ 0 then (1 : Nat) else 0) = 1 := by simp [hq]
      rw [hs, Nat.cast_one, mul_one]
      calc
        _ ≤ d q * 1 := mul_le_mul_of_nonneg_left (ha q (eval f q)).2 (hd.1 q)
        _ = _ := by dsimp [r]; ring
    · have h0 : eval f q = 0 := not_ne_iff.mp hq
      simp [h0]
  have hc' (f : Table) (hf : f ≠ 0) : c - e0 ≤ score r f := by
    have hh := (hc f hf).trans (hdominates f)
    linarith
  have hbound := no_better_mass r hr (c - e0) hc'
  rw [hr_sum] at hbound
  change e0 ≤ e at he
  linarith

def mix (e : K) (_q : Query) (y : ZMod 3) : K := if y = 0 then e else 1

theorem mix_acceptance (e : K) (f : Table) :
    acceptance strategy (mix e) f = e + (1 - e) * score (strategy : Query → K) f := by
  have hs := (strategy_law (K := K)).2
  have he : (∑ q : Query, strategy q * e) = e := by
    rw [← Finset.sum_mul, hs, one_mul]
  calc
    acceptance strategy (mix e) f =
        (∑ q : Query, strategy q * e) + (1 - e) * score (strategy : Query → K) f := by
      simp only [acceptance, score, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      rw [hit_eq]
      by_cases hq : eval f q = 0
      · simp [hq, mix]
      · simp [hq, mix]
        ring
    _ = _ := by rw [he]

theorem mix_zero (e : K) : acceptance strategy (mix e) 0 = e := by
  simp only [acceptance, mix, eval_zero, ite_true, ← Finset.sum_mul,
    (strategy_law (K := K)).2, one_mul]

theorem tradeoff (e : K) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) :
    IsGreatest {c : K | ∃ (d : Query → K) (a : Query → ZMod 3 → K),
      Law d ∧ (∀ q y, 0 ≤ a q y ∧ a q y ≤ 1) ∧ acceptance d a 0 ≤ e ∧
        ∀ f : Table, f ≠ 0 → c ≤ acceptance d a f} (e + (1 - e) * (16 / 33)) := by
  refine ⟨⟨strategy, mix e, strategy_law, ?_, ?_, ?_⟩, ?_⟩
  · intro _ y
    unfold mix
    split
    · exact ⟨he₀, he₁⟩
    · norm_num
  · rw [mix_zero]
  · intro f hf
    rw [mix_acceptance]
    have hle := mul_le_mul_of_nonneg_left (strategy_guarantee hf) (sub_nonneg.mpr he₁)
    linarith
  · rintro c ⟨d, a, hd, ha, hz, hc⟩
    exact tradeoff_upper d a hd ha e c hz hc

theorem optimal_two_sided_error :
    IsLeast {e : K | ∃ (d : Query → K) (a : Query → ZMod 3 → K),
      Law d ∧ (∀ q y, 0 ≤ a q y ∧ a q y ≤ 1) ∧ acceptance d a 0 ≤ e ∧
        ∀ f : Table, f ≠ 0 → 1 - e ≤ acceptance d a f} (17 / 50) := by
  have h := tradeoff (17 / 50 : K) (by norm_num) (by norm_num)
  have ht : (17 / 50 : K) + (1 - 17 / 50) * (16 / 33) = 1 - 17 / 50 := by norm_num
  refine ⟨?_, ?_⟩
  · obtain ⟨d, a, hd, ha, hz, hc⟩ := h.1
    refine ⟨d, a, hd, ha, hz, ?_⟩
    intro f hf
    rw [← ht]
    exact hc f hf
  · rintro e ⟨d, a, hd, ha, hz, hc⟩
    have hu := tradeoff_upper d a hd ha e (1 - e) hz hc
    linarith

end Protocol

end RandomOR3

#print axioms RandomOR3.exact_one_query
#print axioms RandomOR3.eval_eq
#print axioms RandomOR3.decodeQuery_bijective
#print axioms RandomOR3.decodeTable_bijective
#print axioms RandomOR3.tradeoff
#print axioms RandomOR3.optimal_two_sided_error
