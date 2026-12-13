import Coverage4
import Geometry4

set_option autoImplicit false
open scoped BigOperators

namespace RandomOR4

section Minimax

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A probability distribution on the one legal query, sampled before the response. -/
def Law (d : Query → K) : Prop := (∀ q, 0 ≤ d q) ∧ (∑ q, d q) = 1

def score (d : Query → K) (f : Table) : K := ∑ q, d q * (hit f q : K)

def strategy (q : Query) : K := (ticket q : K) / 1732

theorem strategy_law : Law (strategy : Query → K) := by
  constructor
  · intro q
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · unfold strategy
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, tickets_total]
    norm_num

theorem strategy_guarantee {f : Table} (hf : f ≠ (0,0)) :
    156 / 433 ≤ score (strategy : Query → K) f := by
  have h : (624 : K) ≤ ∑ q : Query, (ticket q : K) * (hit f q : K) := by
    exact_mod_cast ticket_lower f hf
  have hscore : score (strategy : Query → K) f =
      (∑ q : Query, (ticket q : K) * (hit f q : K)) / 1732 := by
    unfold score strategy
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hscore]
  calc
    156 / (433 : K) = 624 / 1732 := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)

/-- Average against the 168 nonzero tables in the integer dual certificate. -/
private theorem no_better_mass (d : Query → K) (hd : ∀ q, 0 ≤ d q) (c : K)
    (hc : ∀ f : Table, f ≠ (0,0) → c ≤ score d f) :
    c ≤ (156 / 433) * ∑ q, d q := by
  have htotal : (∑ i : Index, ((hard i).2 : K)) = 3464 := by
    rw [← Nat.cast_sum, witnesses_total]
    norm_num
  have hcap (q : Query) : (∑ i : Index, ((hard i).2 : K) * (hit (hard i).1 q : K)) ≤ 1248 := by
    rcases q with ⟨a,b⟩
    exact_mod_cast point_cap a b
  have hlow : (3464 : K) * c ≤ ∑ i : Index, ((hard i).2 : K) * score d (hard i).1 := by
    rw [← htotal, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hc _ (witnesses_nonzero i)) (Nat.cast_nonneg _)
  have hswap : (∑ i : Index, ((hard i).2 : K) * score d (hard i).1) =
      ∑ q : Query, d q * (∑ i : Index, ((hard i).2 : K) * (hit (hard i).1 q : K)) := by
    simp only [score, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hu : (∑ i : Index, ((hard i).2 : K) * score d (hard i).1) ≤ (∑ q, d q) * 1248 := by
    rw [hswap, Finset.sum_mul]
    exact Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hcap q) (hd q))
  calc
    c = ((3464 : K) * c) / 3464 := by ring
    _ ≤ ((∑ q, d q) * 1248) / 3464 :=
      div_le_div_of_nonneg_right (hlow.trans hu) (by norm_num)
    _ = (156 / 433) * ∑ q, d q := by ring

/-- One query and arbitrary randomized postprocessing. Any no-query branch can be
represented by sampling a query and ignoring its response. -/
def acceptance (d : Query → K) (a : Query → ZMod 3 → K) (f : Table) : K :=
  ∑ q, d q * a q (eval f q)

/-- A false-positive budget e gives exactly e + (1-e)*156/433 as the optimal
worst-case true-positive probability. The upper bound holds for any postprocessor. -/
theorem tradeoff_upper (d : Query → K) (a : Query → ZMod 3 → K)
    (hd : Law d) (ha : ∀ q y, 0 ≤ a q y ∧ a q y ≤ 1) (e c : K)
    (he : acceptance d a (0,0) ≤ e)
    (hc : ∀ f : Table, f ≠ (0,0) → c ≤ acceptance d a f) :
    c ≤ e + (1 - e) * (156 / 433) := by
  let e0 := acceptance d a (0,0)
  let r : Query → K := fun q => d q * (1 - a q 0)
  have hr (q : Query) : 0 ≤ r q := mul_nonneg (hd.1 q) (sub_nonneg.mpr (ha q 0).2)
  have hr_sum : (∑ q, r q) = 1 - e0 := by
    simp only [r, mul_sub, mul_one, Finset.sum_sub_distrib, hd.2, e0, acceptance, eval_zero]
  have hdominates (f : Table) : acceptance d a f ≤ e0 + score r f := by
    simp only [e0, acceptance, eval_zero, score, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    rw [hit_as_indicator]
    by_cases hq : eval f q ≠ 0
    · have hs : (if eval f q ≠ 0 then (1 : Nat) else 0) = 1 := by simp [hq]
      rw [hs, Nat.cast_one, mul_one]
      calc
        _ ≤ d q * 1 := mul_le_mul_of_nonneg_left (ha q (eval f q)).2 (hd.1 q)
        _ = _ := by dsimp [r]; ring
    · have h0 : eval f q = 0 := not_ne_iff.mp hq
      simp [h0]
  have hc' (f : Table) (hf : f ≠ (0,0)) : c - e0 ≤ score r f := by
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
      rw [hit_as_indicator]
      by_cases hq : eval f q = 0
      · simp [hq, mix]
      · simp [hq, mix]
        ring
    _ = _ := by rw [he]

theorem mix_zero (e : K) : acceptance strategy (mix e) (0,0) = e := by
  simp only [acceptance, mix, eval_zero, ite_true, ← Finset.sum_mul,
    (strategy_law (K := K)).2, one_mul]

theorem tradeoff (e : K) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) :
    IsGreatest {c : K | ∃ (d : Query → K) (a : Query → ZMod 3 → K),
      Law d ∧ (∀ q y, 0 ≤ a q y ∧ a q y ≤ 1) ∧ acceptance d a (0,0) ≤ e ∧
        ∀ f : Table, f ≠ (0,0) → c ≤ acceptance d a f} (e + (1 - e) * (156 / 433)) := by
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
      Law d ∧ (∀ q y, 0 ≤ a q y ∧ a q y ≤ 1) ∧ acceptance d a (0,0) ≤ e ∧
        ∀ f : Table, f ≠ (0,0) → 1 - e ≤ acceptance d a f} (277 / 710) := by
  have h := tradeoff (277 / 710 : K) (by norm_num) (by norm_num)
  have ht : (277 / 710 : K) + (1 - 277 / 710) * (156 / 433) = 1 - 277 / 710 := by norm_num
  refine ⟨?_, ?_⟩
  · obtain ⟨d, a, hd, ha, hz, hc⟩ := h.1
    refine ⟨d, a, hd, ha, hz, ?_⟩
    intro f hf
    rw [← ht]
    exact hc f hf
  · rintro e ⟨d, a, hd, ha, hz, hc⟩
    have hu := tradeoff_upper d a hd ha e (1 - e) hz hc
    linarith

theorem exact_one_sided :
    IsGreatest {c : K | ∃ (d : Query → K) (a : Query → ZMod 3 → K),
      Law d ∧ (∀ q y, 0 ≤ a q y ∧ a q y ≤ 1) ∧ acceptance d a (0,0) ≤ 0 ∧
        ∀ f : Table, f ≠ (0,0) → c ≤ acceptance d a f} (156 / 433) := by
  simpa using tradeoff (0 : K) (by norm_num) (by norm_num)

end Minimax
end RandomOR4

#print axioms RandomOR4.exact_one_sided
#print axioms RandomOR4.tradeoff
#print axioms RandomOR4.optimal_two_sided_error
#print axioms RandomOR4.eval_factor
#print axioms RandomOR4.decodeTable_bijective
#print axioms RandomOR4.decodeQuery_bijective
#print axioms RandomOR4.pair_lower
