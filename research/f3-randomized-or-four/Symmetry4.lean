import Core4

set_option autoImplicit false
open scoped BigOperators

namespace RandomOR4

private theorem pop_exact : ∀ t : Half, pc8 t.val =
    ∑ x : V3, if t.val.testBit x.val then 1 else 0 := by decide +kernel

private theorem mask_bits : ∀ (q : Q3) (x : V3),
    (faceMask q).testBit x.val = RandomOR3.face q x := by decide +kernel

theorem count_equiv (f : Half) (q : Q3) : count3 f q = RandomOR3.count f q := by
  let t : Half := ⟨f.val &&& faceMask q, lt_of_le_of_lt Nat.and_le_left f.isLt⟩
  change pc8 t.val = RandomOR3.count f q
  rw [pop_exact]
  simp only [t, Nat.testBit_land, mask_bits, RandomOR3.count]

/-- Reindexing eight truth table entries by a bit flip or swap. -/
def twist (g : Sym) (f : Half) : Half :=
  Fin.ofNat 256 (match g.val with
  | 0 => (f.val &&& 170) / 2 + (f.val &&& 85) * 2
  | 1 => (f.val &&& 204) / 4 + (f.val &&& 51) * 4
  | 2 => (f.val &&& 240) / 16 + (f.val &&& 15) * 16
  | 3 => (f.val &&& 68) / 2 + (f.val &&& 153) + (f.val &&& 34) * 2
  | _ => (f.val &&& 48) / 4 + (f.val &&& 195) + (f.val &&& 12) * 4
  )

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem twist_bits : ∀ (g : Sym) (f : Half) (x : V3),
    (twist g f).val.testBit x.val = f.val.testBit (vertexPerm g x).val := by
  decide +kernel

private theorem vertex_inv : ∀ (g : Sym) (x : V3),
    vertexPerm g (vertexPerm g x) = x := by decide +kernel

private theorem query_inv : ∀ (g : Sym) (q : Q3),
    queryPerm g (queryPerm g q) = q := by decide +kernel

private theorem dim_perm : ∀ (g : Sym) (q : Q3),
    RandomOR3.dim (queryPerm g q) = RandomOR3.dim q := by decide +kernel

private theorem face_perm : ∀ (g : Sym) (q : Q3) (x : V3),
    RandomOR3.face (queryPerm g q) (vertexPerm g x) = RandomOR3.face q x := by decide +kernel

private theorem count_twist (g : Sym) (f : Half) (q : Q3) :
    count3 (twist g f) q = count3 f (queryPerm g q) := by
  repeat rw [count_equiv]
  unfold RandomOR3.count
  let e : V3 ≃ V3 := ⟨vertexPerm g, vertexPerm g, vertex_inv g, vertex_inv g⟩
  apply Finset.sum_equiv e (by simp)
  intro x _
  change (if (twist g f).val.testBit x.val && RandomOR3.face q x then 1 else 0) =
    if f.val.testBit (vertexPerm g x).val &&
      RandomOR3.face (queryPerm g q) (vertexPerm g x) then 1 else 0
  rw [twist_bits, face_perm]

private def part (f b : Half) (q : Q3) : Nat :=
  weight (RandomOR3.dim q) * detect (count3 f q) +
  weight (RandomOR3.dim q) * detect (count3 b q) +
  weight (RandomOR3.dim q + 1) * detect (count3 f q + count3 b q)

theorem pairScore_twist (g : Sym) (f b : Half) :
    pairScore (twist g f) (twist g b) = pairScore f b := by
  let e : Q3 ≃ Q3 := ⟨queryPerm g, queryPerm g, query_inv g, query_inv g⟩
  change (∑ q, part (twist g f) (twist g b) q) = (∑ q, part f b q)
  apply Finset.sum_equiv e (by simp)
  intro q _
  change part (twist g f) (twist g b) q = part f b (queryPerm g q)
  simp only [part, count_twist, dim_perm]

private theorem twist_zero : ∀ g : Sym, twist g 0 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem twist_inv : ∀ (g : Sym) (a : Half), twist g (twist g a) = a := by decide +kernel

private theorem twist_eq_zero (g : Sym) (a : Half) : twist g a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [← twist_inv g a, h, twist_zero]
  · rintro rfl
    exact twist_zero g

def prep : List Sym → Half → Half
  | [], f => f
  | s :: ss, f => prep ss (twist s f)

theorem prep_eq_zero (l : List Sym) (f : Half) : prep l f = 0 ↔ f = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih => simp only [prep, ih, twist_eq_zero]

theorem prep_score (l : List Sym) (f b : Half) :
    pairScore (prep l f) (prep l b) = pairScore f b := by
  induction l generalizing f b with
  | nil => rfl
  | cons g l ih => simp only [prep, ih, pairScore_twist]

def normPath (f : Half) : List Sym := normalizePaths.getD f.val []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem normalized : ∀ f : Half, prep (normPath f) f ∈ halfReps := by decide +kernel

end RandomOR4
