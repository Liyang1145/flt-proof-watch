import GreedyOR
import OverlapFamily
import ElevenGray
import ElevenEdge
import ElevenResidue
import ElevenGroup

namespace ElevenOR

open RankLinear PairOR

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

noncomputable section
variable {m : ℕ}

private def start (m : ℕ) (j : Fin (2^m / 5)) (i : Fin 4) : Fin m → Bool :=
  ElevenGray.gray m (ElevenGroup.full (2^m) j i.castSucc)

private def finish (m : ℕ) (j : Fin (2^m / 5)) (i : Fin 4) : Fin m → Bool :=
  ElevenGray.gray m (ElevenGroup.full (2^m) j i.succ)

private theorem neighbors (m : ℕ) (j : Fin (2^m / 5)) (i : Fin 4) :
    ∃ t, start m j i t ≠ finish m j i t ∧ ∀ l, l ≠ t → start m j i l = finish m j i l :=
  ElevenGray.gray_adjacent m _ _ (ElevenGroup.full_succ_val _ _ _)

private def coord (m : ℕ) (j : Fin (2^m / 5)) (i : Fin 4) : Fin m :=
  (neighbors m j i).choose

private theorem coord_spec (m : ℕ) (j : Fin (2^m / 5)) (i : Fin 4) :
    start m j i (coord m j i) ≠ finish m j i (coord m j i) ∧
      ∀ l, l ≠ coord m j i → start m j i l = finish m j i l :=
  (neighbors m j i).choose_spec

def tailBudget (m : ℕ) : ℕ := 4 * (2^m / 5) + 2^m % 5

/-- Four oriented edges per full Gray segment of five; individual points at the end. -/
def tailPoints (m : ℕ) : Fin (tailBudget m) → Fin m → ZMod 11 :=
  Fin.append
    (fun k : Fin (4 * (2^m / 5)) =>
      let (i,j) := (finProdFinEquiv.symm k : Fin 4 × Fin (2^m / 5))
      ElevenEdge.edge (start m j i) (coord m j i))
    (fun k : Fin (2^m % 5) => ElevenEdge.point (ElevenGray.gray m (ElevenGroup.last (2^m) k)))

theorem bounded_kernel (m : ℕ) (c : Table (ZMod 11) m)
    (hc : ∀ x, (c x).val ≤ 8) (h : ∀ i, eval (tailPoints m i) c = 0) : c = 0 := by
  funext x
  obtain ⟨j, rfl⟩ := ElevenGray.gray_surjective m x
  rcases ElevenGroup.cover (2^m) j with ⟨g, a, rfl⟩ | ⟨a, rfl⟩
  · let d (k : Fin 5) := c (ElevenGray.gray m (ElevenGroup.full (2^m) g k))
    have hd (i : Fin 4) : d i.succ = 4*d i.castSucc := by
      have h0 := h (Fin.castAdd (2^m % 5) (finProdFinEquiv (i,g)))
      have H : eval (ElevenEdge.edge (start m g i) (coord m g i)) c = 0 := by
        simpa only [tailPoints, Fin.append_left, Equiv.symm_apply_apply] using h0
      exact (ElevenEdge.eval_edge_eq_zero_iff (coord_spec m g i).1 (coord_spec m g i).2 c).mp H
    exact ElevenResidue.block d (fun _ => hc _) hd a
  · have h0 := h (Fin.natAdd (4*(2^m/5)) a)
    simpa only [tailPoints, Fin.append_right, ElevenEdge.eval_point, Pi.zero_apply] using h0

def cost (n : ℕ) : ℕ := (2^n + 9)/10

theorem tailBudget_eq_cost (m : ℕ) : tailBudget m = cost (m+3) := by
  rw [tailBudget, ElevenGroup.budget, cost, pow_add]
  norm_num
  rw [Nat.mul_comm]

/-- The optimal fixed evaluation family over the eleven-element field. -/
theorem exists_optimal_family (n : ℕ) :
    ∃ z : Fin (cost n) → Fin n → ZMod 11, IsDetector z := by
  by_cases hn : n < 3
  · have hsmall : 2^n ≤ cost n * 1 * 2^3 := by
      interval_cases n <;> decide
    exact RankGreedy.block_fixed_queries_of_budget
      (K := ZMod 11) (p := 11) (d := 1) (by simp)
      (by decide : 2^3 < 11) hsmall
  · obtain ⟨m, hm⟩ : ∃ m, n=m+3 := ⟨n-3, by omega⟩
    subst n
    rw [← tailBudget_eq_cost]
    refine ⟨fun i => RankBlock.pad (tailPoints m i) 3, ?_⟩
    intro A
    let c : Table (ZMod 11) m := fun s => (RankBlock.count 3 A s : ZMod 11)
    rw [← RankBlock.pack_ne_zero_iff (by decide : 2^3 < 11)]
    simp_rw [RankBlock.interpolate_pad (by decide : 2^3 < 11)]
    constructor
    · rintro ⟨i, hi⟩ hc
      change c = 0 at hc
      apply hi
      change (1/2 : ZMod 11)^3 * eval (tailPoints m i) c = 0
      rw [hc, map_zero, mul_zero]
    · intro hc
      change c ≠ 0 at hc
      have hv (s : Fin m → Bool) : (c s).val ≤ 8 := by
        have h := RankBlock.count_le 3 A s
        have hs : RankBlock.count 3 A s < 11 := lt_of_le_of_lt h (by decide)
        change ((RankBlock.count 3 A s : ZMod 11)).val ≤ 8
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs]
        exact h
      have he := not_forall.mp (mt (bounded_kernel m c hv) hc)
      obtain ⟨i, hi⟩ := he
      exact ⟨i, mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero (by decide))) hi⟩

theorem adaptive_iff (n q : ℕ) :
    (∃ T : Tree (ZMod 11) (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ cost n ≤ q := by
  constructor
  · rintro ⟨T, hc, _, hq⟩
    have h := T.or_budget (p := 11) (d := 1) (by simp) hc hq
    exact (ceiling_budget_iff _ _ (by decide : 0 < 10)).mpr (by simpa using h)
  · intro h
    obtain ⟨z, hz⟩ := exists_optimal_family n
    exact hz.tree h

theorem fixed_iff (n q : ℕ) :
    (∃ z : Fin q → Fin n → ZMod 11, IsDetector z) ↔ cost n ≤ q := by
  constructor
  · rintro ⟨z,hz⟩
    exact (adaptive_iff n q).mp (hz.tree le_rfl)
  · intro h
    obtain ⟨z,hz⟩ := exists_optimal_family n
    exact hz.weaken h

end

end ElevenOR
