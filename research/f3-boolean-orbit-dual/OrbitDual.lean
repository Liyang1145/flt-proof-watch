import OrbitProfiles
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open scoped BigOperators
namespace OrbitAction
open AdaptiveOR

abbrev Witness (n : Nat) := Fin 5 × Sym n

theorem sym_card_pos (n : Nat) : 0 < Fintype.card (Sym n) := by
  let : Nonempty (Sym n) := ⟨(Equiv.refl _, fun _ => false)⟩
  exact Fintype.card_pos

def weight {n : Nat} (tickets : Fin 5 → Nat) (denominator : Nat) (w : Witness n) : ℚ :=
  (tickets w.1 : ℚ) / ((Fintype.card (Sym n) : ℚ) * denominator)

def world {n : Nat} (masks : Fin 5 → Nat) (w : Witness n) : Table n :=
  fun v => fromMask (masks w.1) (actV w.2 v)

theorem world_nonzero {n : Nat} (masks : Fin 5 → Nat)
    (hn : ∀ i : Fin 5, ∃ v : Vertex n, fromMask (masks i) v = true) (w : Witness n) :
    world masks w ≠ (fun _ => false) := by
  obtain ⟨v, hv⟩ := hn w.1
  obtain ⟨x, hx⟩ := (equivV w.2).surjective v
  change actV w.2 x = v at hx
  intro hf
  have he := congrFun hf x
  simp [world, hx, hv] at he

theorem weight_law {n : Nat} (tickets : Fin 5 → Nat) (den : Nat) (hd : 0 < den)
    (ht : (∑ i, tickets i) = den) : Law (weight (n := n) tickets den) := by
  let c : ℚ := Fintype.card (Sym n)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast sym_card_pos n
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  have hcd := mul_pos hc hd'
  constructor
  · intro w
    exact div_nonneg (Nat.cast_nonneg _) hcd.le
  · unfold weight
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin 5, ∑ _g : Sym n, (tickets i : ℚ) / (c * den)) = 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_div, ← Nat.cast_sum, ht]
    field_simp [hc.ne', hd'.ne']
    rfl

theorem hit_weight_cap {n : Nat} (masks tickets : Fin 5 → Nat) (den cap : Nat)
    (hd : 0 < den)
    (h : ∀ d ≤ n, (∑ q ∈ slice n d, profile masks tickets q) ≤ cap * (slice n d).card)
    (q : Query n) :
    (∑ w : Witness n, weight tickets den w * hitWeight (eval (world masks w) q)) ≤
      (cap : ℚ) / den := by
  let c : ℚ := Fintype.card (Sym n)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast sym_card_pos n
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  have hcd := mul_pos hc hd'
  have he (w : Witness n) :
      weight tickets den w * hitWeight (eval (world masks w) q) =
        ((tickets w.1 * response (fromMask (masks w.1)) (actQ w.2 q) : Nat) : ℚ) / (c * den) := by
    have hw := eval_action w.2 (fromMask (n := n) (masks w.1)) q
    change eval (world masks w) q = _ at hw
    rw [hw, ← response_indicator]
    push_cast
    unfold weight
    change (tickets w.1 : ℚ) / (c * den) * _ = _
    ring
  have hs :
      (∑ w : Witness n, tickets w.1 * response (fromMask (masks w.1)) (actQ w.2 q)) =
        ∑ g : Sym n, profile masks tickets (actQ g q) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hcap : ((∑ g : Sym n, profile masks tickets (actQ g q) : Nat) : ℚ) ≤ c * cap := by
    dsimp [c]
    exact_mod_cast transfer_cap (profile masks tickets) cap h q
  calc
    _ = ((∑ g : Sym n, profile masks tickets (actQ g q) : Nat) : ℚ) / (c * den) := by
      simp only [he, ← Finset.sum_div, ← Nat.cast_sum, hs]
    _ ≤ (c * cap) / (c * den) := div_le_div_of_nonneg_right hcap hcd.le
    _ = _ := by field_simp [hc.ne', hd'.ne']
end OrbitAction
