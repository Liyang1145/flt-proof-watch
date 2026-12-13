import CubeSupport

set_option autoImplicit false
open scoped BigOperators

namespace UniformMLE

variable {F : Type*} [Field F]

/-- A product of the factors whose roots are the specified coordinate values. -/
def rootTable {n : Nat} (r : Point F n) : Table F n :=
  fun x => ∏ i, ((if x i then 1 else 0) - r i)

theorem root_interpolation {n : Nat} (r p : Point F n) :
    interpolate (rootTable r) p = ∏ i, (p i - r i) := by
  unfold interpolate rootTable
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    ((if b then 1 else 0) - r i) * coordinateWeight (p i) b)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.univ_bool]
  simp [coordinateWeight, Finset.sum_insert]
  ring

variable [DecidableEq F]

theorem root_nonzero {n : Nat} (r : Point F n) : ∃ x, rootTable r x ≠ 0 := by
  refine ⟨fun i => decide (r i = 0), ?_⟩
  unfold rootTable
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  by_cases h : r i = 0
  · simp [h]
  · simp [h]

theorem hit_product {I : Type*} [Fintype I] (v : I → F) :
    hit (∏ i, v i) = ∏ i, hit (v i) := by
  unfold hit
  rw [Fintype.prod_boole]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]

variable [Fintype F]

private theorem sub_hit_left (a : F) : (∑ x : F, hit (x - a)) = Fintype.card F - 1 := by
  unfold hit
  simp only [sub_ne_zero]
  have h : (Finset.univ : Finset F).filter (fun x => x ≠ a) = Finset.univ.erase a := by
    ext x
    simp
  rw [Finset.sum_boole, h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  rfl

theorem root_uniform_hits {n : Nat} (r : Point F n) : hits (rootTable r) = (Fintype.card F - 1)^n := by
  unfold hits
  simp only [root_interpolation, hit_product]
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : F) => hit (x - r i))]
  simp [sub_hit_left]

theorem fixed_query_root_hits {n : Nat} (p : Point F n) :
    (∑ r : Point F n, hit (interpolate (rootTable r) p)) = (Fintype.card F - 1)^n := by
  simp only [root_interpolation, hit_product]
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : F) => hit (p i - x))]
  have h (a : F) : (∑ x : F, hit (a - x)) = Fintype.card F - 1 := by
    simpa only [hit, sub_ne_zero, ne_comm] using sub_hit_left a
  simp [h]

theorem boolean_sharp {n : Nat} :
    hits (fun x : Vertex n => if ∀ i, x i = true then (1 : F) else 0) =
      (Fintype.card F - 1)^n := by
  have hr : rootTable (fun _ : Fin n => (0 : F)) =
      (fun x : Vertex n => if ∀ i, x i = true then (1 : F) else 0) := by
    funext x
    simp [rootTable, Fintype.prod_boole]
  rw [← hr]
  exact root_uniform_hits _

end UniformMLE
