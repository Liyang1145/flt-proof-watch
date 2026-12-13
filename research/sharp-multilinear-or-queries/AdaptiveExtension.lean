import Adaptive
import LinearExtension

namespace PairOR.Tree

/-- A scalar answer with `d` additive prime-field coordinates can cover at
most `d * (p - 1)` Boolean positions on average along the all-zero path. -/
theorem extension_path_bound {p d : ℕ} [Fact p.Prime] {K V : Type*}
    [Field K] [Fintype V] (e : K ≃+ (Fin d → ZMod p))
    (T : Tree K V) (hc : T.Correct) :
    Fintype.card V ≤ (T.queries (fun _ => false)).length * d * (p - 1) := by
  apply (or_measurements_addEquiv_iff e _ V).mp
  refine ⟨(T.queries (fun _ => false)).get, fun A => ?_⟩
  rw [← T.zero_rows_detect hc A]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, List.mem_iff_get.mpr ⟨i, rfl⟩, hi⟩
  · rintro ⟨a, ha, hne⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i, hne⟩

/-- Over the nine-element field, any exact adaptive linear OR tree
requires at least one query per four truth-table entries on the zero input. -/
theorem nine_path_bound {K : Type*} [Field K] (e : K ≃+ (Fin 2 → ZMod 3))
    {n : ℕ} (hn : 2 ≤ n) (T : Tree K (Fin n → Bool)) (hc : T.Correct) :
    2 ^ (n - 2) ≤ (T.queries (fun _ => false)).length := by
  have h := T.extension_path_bound e hc
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ 2 by decide)
  rw [← pow_add, Nat.sub_add_cancel hn]
  exact h

end PairOR.Tree

namespace PairOR.Tree

/-- The zero path of any correct tree over a field of order `p ^ d`
must meet the full linear-measurement lower bound. -/
theorem extension_card_path_bound {p d : ℕ} [Fact p.Prime] {K V : Type*}
    [Field K] [Fintype K] [Fintype V] (hK : Fintype.card K = p ^ d)
    (T : Tree K V) (hc : T.Correct) :
    Fintype.card V ≤ (T.queries (fun _ => false)).length * d * (p - 1) := by
  apply (or_measurements_card_iff hK _ V).mp
  refine ⟨(T.queries (fun _ => false)).get, fun A => ?_⟩
  rw [← T.zero_rows_detect hc A]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, List.mem_iff_get.mpr ⟨i, rfl⟩, hi⟩
  · rintro ⟨a, ha, hne⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i, hne⟩

/-- Over the nine-element field, any exact adaptive linear OR tree
requires at least one query per four truth-table entries on the zero input. -/
theorem nine_card_path_bound {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 9)
    {n : ℕ} (hn : 2 ≤ n) (T : Tree K (Fin n → Bool)) (hc : T.Correct) :
    2 ^ (n - 2) ≤ (T.queries (fun _ => false)).length := by
  have h := T.extension_card_path_bound (p := 3) (d := 2) hK hc
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ 2 by decide)
  rw [← pow_add, Nat.sub_add_cancel hn]
  exact h

end PairOR.Tree
