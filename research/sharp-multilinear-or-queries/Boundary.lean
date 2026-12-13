import PairOR

namespace PairOR

/-- A zero-dimensional table still has one entry: zero budget does not suffice. -/
theorem zero_evaluation_optimum (K : Type) [Field K] (q : ℕ) :
    (∃ z : Fin q → Fin 0 → K, ∀ A : (Fin 0 → Bool) → Bool,
      (∃ t, interpolate (z t) A ≠ 0) ↔ ∃ x, A x = true) ↔ 1 ≤ q := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨t, _⟩ := (hz (fun _ => true)).mpr ⟨Fin.elim0, rfl⟩
    have ht := t.isLt
    omega
  · intro h
    let t : Fin q := ⟨0, h⟩
    refine ⟨fun _ _ => 0, fun A => ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      by_contra! hnone
      simp [interpolate, hnone] at hi
    · rintro ⟨x, hx⟩
      refine ⟨t, ?_⟩
      have ha (y : Fin 0 → Bool) : A y = true := by
        have eq : y = x := funext (fun i => Fin.elim0 i)
        simpa [eq] using hx
      simp [interpolate, ha]

theorem three_evaluation_optimum_all (n q : ℕ) :
    (∃ z : Fin q → Fin n → ZMod 3, ∀ A : (Fin n → Bool) → Bool,
      (∃ t, interpolate (z t) A ≠ 0) ↔ ∃ x, A x = true) ↔ 2^(n-1) ≤ q := by
  by_cases h : n = 0
  · subst n
    simpa using zero_evaluation_optimum (ZMod 3) q
  · exact three_evaluation_optimum n q (by omega)

end PairOR
