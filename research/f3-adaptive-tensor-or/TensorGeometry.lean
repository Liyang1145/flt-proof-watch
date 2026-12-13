import Geometry4
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
open scoped BigOperators

namespace TensorOR

abbrev F := ZMod 3
abbrev Corner := Bool × RandomOR4.V3
abbrev BlockQuery := RandomOR4.Query
abbrev BlockTable := RandomOR4.Table
abbrev Query (b : Nat) := Fin b → BlockQuery
abbrev Vertex (b : Nat) := Fin b → Corner
abbrev Table (b : Nat) := Vertex b → Bool

def bit (f : BlockTable) (x : Corner) : Bool :=
  if x.1 then (RandomOR4.decodeTable f).2 x.2 else (RandomOR4.decodeTable f).1 x.2

def cornerWeight (q : BlockQuery) (x : Corner) : F :=
  (if x.1 then RandomOR4.last q.2 else 1 - RandomOR4.last q.2) *
    ∏ i : Fin 3, if x.2.val.testBit i.val then (RandomOR3.digit q.1 i : F)
      else 1 - (RandomOR3.digit q.1 i : F)

theorem block_interpolation (f : BlockTable) (q : BlockQuery) :
    (∑ x : Corner, if bit f x then cornerWeight q x else 0) = RandomOR4.eval f q := by
  rw [Fintype.sum_prod_type, Fintype.univ_bool]
  simp [bit, cornerWeight, RandomOR4.decodeTable, RandomOR3.decodeTable, RandomOR4.eval,
    RandomOR3.eval, Finset.mul_sum, mul_ite, add_comm]

def interpolate {b : Nat} (f : Table b) (q : Query b) : F :=
  ∑ x : Vertex b, if f x then (∏ i, cornerWeight (q i) (x i)) else 0

def tensor {b : Nat} (f : Fin b → BlockTable) : Table b :=
  fun x => decide (∀ i, bit (f i) (x i) = true)

theorem interpolation_tensor {b : Nat} (f : Fin b → BlockTable) (q : Query b) :
    interpolate (tensor f) q = ∏ i, RandomOR4.eval (f i) (q i) := by
  simp only [← block_interpolation, Fintype.prod_sum, interpolate]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∀ i, bit (f i) (x i) = true
  · simp [tensor, hx]
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    have hzero : (∏ j, if bit (f j) (x j) then cornerWeight (q j) (x j) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hnot : ¬ ∀ j, bit (f j) (x j) = true := fun h => hi (h i)
    simp [tensor, hnot, hzero]

theorem interpolate_zero {b : Nat} (q : Query b) : interpolate (fun _ => false) q = 0 := by
  simp [interpolate]

def atCorner (x : Corner) : BlockQuery :=
  (Fin.ofNat 27 (∑ i : Fin 3, if x.2.val.testBit i.val then 3^i.val else 0),
    if x.1 then 1 else 0)

theorem corner_delta : ∀ x y : Corner,
    cornerWeight (atCorner x) y = if x = y then 1 else 0 := by decide +kernel

theorem interpolation_on_cube {b : Nat} (f : Table b) (x : Vertex b) :
    interpolate f (fun i => atCorner (x i)) = if f x then 1 else 0 := by
  unfold interpolate
  classical
  rw [Finset.sum_eq_single x]
  · simp [corner_delta]
  · intro y _ hy
    have hxy : ¬∀ i, x i = y i := fun e => hy (funext e).symm
    have hprod : (∏ i, cornerWeight (atCorner (x i)) (y i)) = 0 := by
      simp only [corner_delta, Fintype.prod_boole]
      simp [hxy]
    simp [hprod]
  · simp

theorem exists_bit_of_ne_zero (f : BlockTable) (hf : f ≠ (0,0)) :
    ∃ x : Corner, bit f x = true := by
  by_contra! h
  apply hf
  apply RandomOR4.decodeTable_bijective.injective
  apply Prod.ext
  · funext x
    have hh := h (false,x)
    simpa [bit, RandomOR4.decodeTable, RandomOR3.decodeTable] using hh
  · funext x
    have hh := h (true,x)
    simpa [bit, RandomOR4.decodeTable, RandomOR3.decodeTable] using hh

theorem tensor_ne_zero {b : Nat} (f : Fin b → BlockTable) (hf : ∀ i, f i ≠ (0,0)) :
    tensor f ≠ (fun _ => false) := by
  classical
  choose x hx using fun i => exists_bit_of_ne_zero (f i) (hf i)
  intro he
  have h := congrFun he x
  simp [tensor, hx] at h

theorem query_encoding_bijective (b : Nat) :
    Function.Bijective (fun (q : Query b) i => RandomOR4.decodeQuery (q i)) := by
  let e := Equiv.ofBijective _ RandomOR4.decodeQuery_bijective
  exact (Equiv.piCongrRight fun _ : Fin b => e).bijective

theorem number_of_entries (b : Nat) : Fintype.card (Vertex b) = 2 ^ (4 * b) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, pow_mul]
  rfl

theorem number_of_query_points (b : Nat) : Fintype.card (Query b) = 3 ^ (4 * b) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, pow_mul]
  rfl

end TensorOR
