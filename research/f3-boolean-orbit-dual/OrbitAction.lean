import AdaptiveCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false
open scoped BigOperators
namespace OrbitAction
abbrev F := ZMod 3
abbrev Vertex (n : Nat) := Fin n → Bool
abbrev Query (n : Nat) := Fin n → Option Bool
abbrev Table (n : Nat) := Vertex n → Bool
abbrev Sym (n : Nat) := Equiv.Perm (Fin n) × Vertex n

def flip (b x : Bool) : Bool := if b then !x else x
def flipQ (b : Bool) (x : Option Bool) : Option Bool := x.map (flip b)

@[simp] theorem flip_flip (b x : Bool) : flip b (flip b x) = x := by
  cases b <;> cases x <;> rfl
@[simp] theorem flipQ_flipQ (b : Bool) (x : Option Bool) : flipQ b (flipQ b x) = x := by
  cases x <;> simp [flipQ]
@[simp] theorem flipQ_none (b : Bool) (x : Option Bool) : flipQ b x = none ↔ x = none := by
  cases x <;> simp [flipQ]
theorem flipQ_comp (b c : Bool) (x : Option Bool) :
    flipQ (flip b c) x = flipQ b (flipQ c x) := by
  cases b <;> cases c <;> cases x with
  | none => rfl
  | some x => cases x <;> rfl
theorem flip_right_inv (b c : Bool) : flip (flip b c) c = b := by
  cases b <;> cases c <;> rfl

def actQ {n : Nat} (g : Sym n) (q : Query n) : Query n :=
  fun i => flipQ (g.2 i) (q (g.1 i))
def actV {n : Nat} (g : Sym n) (v : Vertex n) : Vertex n :=
  fun i => flip (g.2 i) (v (g.1 i))
def equivQ {n : Nat} (g : Sym n) : Equiv.Perm (Query n) where
  toFun := actQ g
  invFun := actQ (g.1.symm, fun i => g.2 (g.1.symm i))
  left_inv x := by funext i; simp [actQ]
  right_inv x := by funext i; simp [actQ]
def equivV {n : Nat} (g : Sym n) : Equiv.Perm (Vertex n) where
  toFun := actV g
  invFun := actV (g.1.symm, fun i => g.2 (g.1.symm i))
  left_inv x := by funext i; simp [actV]
  right_inv x := by funext i; simp [actV]

def rightEquiv {n : Nat} (h : Sym n) : Equiv.Perm (Sym n) where
  toFun g := (g.1.trans h.1, fun i => flip (g.2 i) (h.2 (g.1 i)))
  invFun g := (g.1.trans h.1.symm, fun i => flip (g.2 i) (h.2 ((g.1.trans h.1.symm) i)))
  left_inv g := by
    apply Prod.ext
    · ext i; simp
    · funext i; simp [flip_right_inv]
  right_inv g := by
    apply Prod.ext
    · ext i; simp
    · funext i; simp [flip_right_inv]

theorem rightEquiv_action {n : Nat} (h g : Sym n) (q : Query n) :
    actQ (rightEquiv h g) q = actQ g (actQ h q) := by
  funext i
  exact flipQ_comp _ _ _

def free {n : Nat} (q : Query n) : Finset (Fin n) :=
  Finset.univ.filter fun i => q i = none
def dim {n : Nat} (q : Query n) : Nat := (free q).card
def slice (n d : Nat) : Finset (Query n) :=
  Finset.univ.filter fun q => dim q = d

theorem free_map {n : Nat} (g : Sym n) (q : Query n) :
    (free (actQ g q)).map g.1.toEmbedding = free q := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa [free, actQ] using hj
  · intro hi
    refine Finset.mem_map.mpr ⟨g.1.symm i, ?_, g.1.apply_symm_apply i⟩
    simpa [free, actQ] using hi

theorem dim_action {n : Nat} (g : Sym n) (q : Query n) :
    dim (actQ g q) = dim q := by
  have h := congrArg Finset.card (free_map g q)
  simpa [dim] using h

theorem match_dim {n : Nat} (q r : Query n) (h : dim q = dim r) :
    ∃ g : Sym n, actQ g q = r := by
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_map_finset_eq (free r) (free q) h.symm
  have hh (i : Fin n) : q (σ i) = none ↔ r i = none := by
    have he : σ i ∈ (free r).map σ.toEmbedding ↔ i ∈ free r := by simp
    rw [hs] at he
    simpa [free] using he
  refine ⟨(σ, fun i => (q (σ i) != r i)), ?_⟩
  funext i
  have hi := hh i
  change flipQ (q (σ i) != r i) (q (σ i)) = r i
  generalize q (σ i) = a at *
  generalize r i = b at *
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · simp at hi
  · simp at hi
  · cases a <;> cases b <;> rfl

def num : Option Bool → F
  | none => 2
  | some false => 0
  | some true => 1

def coord (x : Option Bool) (b : Bool) : F := if b then num x else 1 - num x
def eval {n : Nat} (f : Table n) (q : Query n) : F :=
  ∑ v : Vertex n, if f v then (∏ i, coord (q i) (v i)) else 0

theorem coord_flip (b : Bool) (x : Option Bool) (v : Bool) :
    coord (flipQ b x) (flip b v) = coord x v := by
  cases b <;> cases v <;> cases x with
  | none => decide
  | some x => cases x <;> decide

theorem eval_action {n : Nat} (g : Sym n) (f : Table n) (q : Query n) :
    eval (fun v => f (actV g v)) q = eval f (actQ g q) := by
  let e := equivV g
  unfold eval
  rw [← Equiv.sum_comp e (fun v : Vertex n => if f v then (∏ i, coord (actQ g q i) (v i)) else 0)]
  apply Finset.sum_congr rfl
  intro v _
  change (if f (actV g v) then (∏ i, coord (q i) (v i)) else 0) =
    if f (actV g v) then (∏ i, coord (actQ g q i) (actV g v i)) else 0
  by_cases h : f (actV g v) = true
  · simp only [h, ite_true, actQ, actV, coord_flip]
    exact (Equiv.prod_comp g.1 (fun i => coord (q i) (v i))).symm
  · simp [h]

end OrbitAction
