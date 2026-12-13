import PairOR

/-! A query anchored at zero on a prefix sees only the corresponding Boolean face. -/

namespace OverlapAnchor

open PairOR

/-- Prepend `r` copies of `z`, preserving the dimension split for the next stage. -/
def extend {X : Type} (z : X) {m b : ℕ} (x : Fin (m + b) → X) :
    (r : ℕ) → Fin (m + (b + r)) → X
  | 0 => x
  | r + 1 => Fin.cons (α := fun _ => X) z (extend z x r)

/-- Restrict a Boolean table to the face with its first `r` coordinates false. -/
def restrict {m b r : ℕ} (A : (Fin (m + (b + r)) → Bool) → Bool)
    (x : Fin (m + b) → Bool) : Bool :=
  A (extend false x r)

private theorem interpolate_cons_zero {K : Type} [Field K] {n : ℕ} (z : Fin n → K)
    (A : (Fin (n + 1) → Bool) → Bool) :
    interpolate (Fin.cons (α := fun _ => K) 0 z) A =
      interpolate z (fun x => A (Fin.cons (α := fun _ => Bool) false x)) := by
  unfold interpolate
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool]
  have ce (b : Bool) (x : Fin n → Bool) :
      Fin.consEquiv (fun _ : Fin (n+1) => Bool) (b,x) = Fin.cons b x := rfl
  simp only [ce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
    sub_zero, one_mul]

/-- Lifting a query by zero coordinates evaluates precisely the restricted table,
including in characteristic two and for the empty prefix. -/
theorem interpolate_extend {K : Type} [Field K] {m b r : ℕ} (z : Fin (m + b) → K)
    (A : (Fin (m + (b + r)) → Bool) → Bool) :
    interpolate (extend (0 : K) z r) A = interpolate z (restrict A) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [extend, interpolate_cons_zero, ih]
    rfl

end OverlapAnchor
