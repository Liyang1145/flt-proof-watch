import OrbitTensor

set_option autoImplicit false
open scoped BigOperators
namespace MixedOR
open OrbitAction (F coord)
abbrev Cube (I : Type*) := I → Bool
abbrev Query (I : Type*) := I → Option Bool
abbrev Table (I : Type*) := Cube I → Bool

def eval {I : Type*} [Fintype I] [DecidableEq I] (f : Table I) (q : Query I) : F :=
  ∑ v : Cube I, if f v then (∏ i, coord (q i) (v i)) else 0

def combine {I J : Type*} (f : Table I) (g : Table J) : Table (I ⊕ J) :=
  fun v => f (v ∘ Sum.inl) && g (v ∘ Sum.inr)

theorem combine_ne_zero {I J : Type*} (f : Table I) (g : Table J)
    (hf : f ≠ (fun _ => false)) (hg : g ≠ (fun _ => false)) :
    combine f g ≠ (fun _ => false) := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hf
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hg
  have hfv : f v = true := by simpa using hv
  have hgw : g w = true := by simpa using hw
  intro h
  have h' := congrFun h (Sum.elim v w)
  simp [combine, Function.comp_def, hfv, hgw] at h'

theorem eval_combine {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (f : Table I) (g : Table J)
    (q : Query (I ⊕ J)) :
    eval (combine f g) q = eval f (q ∘ Sum.inl) * eval g (q ∘ Sum.inr) := by
  let e : Cube I × Cube J ≃ Cube (I ⊕ J) := (Equiv.sumArrowEquivProdArrow _ _ _).symm
  unfold eval
  rw [← Equiv.sum_comp e (fun v : Cube (I ⊕ J) => if combine f g v then
    (∏ i, coord (q i) (v i)) else 0), Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  change (if f v && g w then (∏ i, coord (q i) (Sum.elim v w i)) else 0) = _
  rw [Fintype.prod_sum_type]
  cases f v <;> cases g w <;> simp

def relabel {I J : Type*} (e : I ≃ J) (f : Table I) : Table J := fun v => f (v ∘ e)

theorem relabel_ne_zero {I J : Type*} (e : I ≃ J) (f : Table I) (hf : f ≠ (fun _ => false)) :
    relabel e f ≠ (fun _ => false) := by
  intro h
  apply hf
  funext v
  have hh := congrFun h (v ∘ e.symm)
  simpa [relabel, Function.comp_def] using hh

theorem eval_relabel {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (e : I ≃ J)
    (f : Table I) (q : Query J) : eval (relabel e f) q = eval f (q ∘ e) := by
  let e' : Cube I ≃ Cube J := Equiv.arrowCongr e (Equiv.refl Bool)
  unfold eval
  rw [← Equiv.sum_comp e' (fun v : Cube J => if relabel e f v then (∏ j, coord (q j) (v j)) else 0)]
  apply Finset.sum_congr rfl
  intro v _
  have hv : relabel e f (e' v) = f v := by simp [relabel, e', Function.comp_def]
  rw [hv]
  congr 1
  have h := Equiv.prod_comp e (fun j : J => coord (q j) ((e' v) j))
  simpa [e', Function.comp_def] using h.symm

theorem eval_all_true {I : Type*} [Fintype I] [DecidableEq I] (q : Query I) : eval (fun _ => true) q = 1 := by
  have hc (i : I) : (∑ b : Bool, coord (q i) b) = 1 := by
    rw [Fintype.univ_bool]
    cases h : q i with
    | none => decide
    | some b => cases b <;> decide
  simp only [eval, ite_true, ← Fintype.prod_sum, hc, Finset.prod_const_one]

theorem eval_all_false {I : Type*} [Fintype I] [DecidableEq I] (q : Query I) : eval (fun _ => false) q = 0 := by
  simp [eval]

def flatten {k b : Nat} (f : OrbitAction.TensorTable k b) : Table (Fin b × Fin k) :=
  fun v => f (fun j i => v (j,i))

theorem flatten_ne_zero {k b : Nat} (f : OrbitAction.TensorTable k b) (hf : f ≠ (fun _ => false)) :
    flatten f ≠ (fun _ => false) := by
  intro h
  apply hf
  funext v
  exact congrFun h (fun p => v p.1 p.2)

theorem eval_flatten {k b : Nat} (f : OrbitAction.TensorTable k b) (q : Query (Fin b × Fin k)) :
    eval (flatten f) q = OrbitAction.tensorEval f (fun j i => q (j,i)) := by
  let e : OrbitAction.TensorVertex k b ≃ Cube (Fin b × Fin k) := (Equiv.curry _ _ _).symm
  unfold eval OrbitAction.tensorEval
  rw [← Equiv.sum_comp e (fun v : Cube (Fin b × Fin k) =>
    if flatten f v then (∏ i, coord (q i) (v i)) else 0)]
  apply Finset.sum_congr rfl
  intro v _
  change (if f v then (∏ p : Fin b × Fin k, coord (q p) (v p.1 p.2)) else 0) = _
  rw [Fintype.prod_prod_type]
end MixedOR
