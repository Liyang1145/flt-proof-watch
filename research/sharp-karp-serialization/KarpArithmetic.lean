import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace KarpLength

theorem triangle_double (v : Nat) (hv : 1 ≤ v) :
    2 * (v*(v-1)/2) = v*(v-1) := by
  have hmod : (v * (v-1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    have hh : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hh with hh | hh
    · simp [hh]
    · have hh' : (v-1)%2 = 0 := by omega
      simp [hh']
  omega

theorem flatten_count_le (D : List (List Nat)) (v : Nat)
    (hD : D.length = v) (hr : ∀ r ∈ D, r.length = v) :
    D.flatten.count 2 ≤ v*v := by
  have hsum : ∀ A : List (List Nat), (∀ r ∈ A, r.length = v) →
      A.flatten.length = A.length * v := by
    intro A
    induction A with
    | nil => simp
    | cons r s ih =>
      intro hr
      have h₁ : r.length = v := hr r (by simp)
      have h₂ : s.flatten.length = s.length*v :=
        ih (fun x hx => hr x (by simp [hx]))
      simp [List.flatten_cons, h₁, h₂, Nat.add_mul, Nat.add_comm]
  exact (List.count_le_length).trans_eq ((hsum D hr).trans (congrArg (fun a : Nat => a*v) hD))

end KarpLength
#print axioms KarpLength.triangle_double
#print axioms KarpLength.flatten_count_le
