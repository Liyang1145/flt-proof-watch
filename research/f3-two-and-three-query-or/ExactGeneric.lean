import Certificate

set_option autoImplicit false
namespace SmallBatch
open AdaptiveOR BatchOR
open RandomOR3 (Query Table eval)

def FeasibleError (T : Nat) (eps : ℚ) : Prop :=
  0 ≤ eps ∧
  ∃ (S : Type) (hS : Fintype S) (r : S → ℚ) (t : S → Tree Query (ZMod 3)),
    let := hS
    Law r ∧
    (∀ s, (zeroPath (t s)).length ≤ T) ∧
    approval r t (fun _ => 0) ≤ eps ∧
    ∀ f : Table, f ≠ 0 → 1-eps ≤ approval r t (eval f)

def FeasibleCoverage (T : Nat) (c : ℚ) : Prop :=
  ∃ (S : Type) (hS : Fintype S) (r : S → ℚ) (qs : S → List Query),
    let := hS
    Law r ∧
    (∀ s, (qs s).length ≤ T) ∧
    ∀ f : Table, f ≠ 0 → c ≤ coverage r qs (eval f)

variable {P W : Type} [Fintype P] [Fintype W] {T D C : Nat}

theorem exact_error (a : Certificate P W T D C) :
    IsLeast {e | FeasibleError T e} (symmetricError a) := by
  have v := value_bounds a
  obtain ⟨h0,hh,_⟩ := symmetric_point (value a) v.1 v.2
  obtain ⟨hl,_,hb,hz,hp⟩ := attained_error a
  constructor
  · exact ⟨h0, Option P, inferInstance, attainingMass a, attaining a, hl, hb, hz.le, hp⟩
  · rintro e ⟨he,S,hS,r,t,hr,hT,hz,hp'⟩
    let := hS
    by_cases hx : e < 1
    · exact lower_error a r hr t hT e he hx hz hp'
    · change symmetricError a ≤ 1/2 at hh
      exact hh.trans (by linarith)

theorem exact_coverage (a : Certificate P W T D C) :
    IsGreatest {c | FeasibleCoverage T c} (value a) := by
  constructor
  · exact ⟨P, inferInstance, queryMass a, a.lists, query_law a, a.lists_length,
      primal_guarantee a⟩
  · rintro c ⟨S,hS,r,qs,hr,hT,hc⟩
    let := hS
    exact no_better_coverage a r hr qs hT c hc
end SmallBatch
