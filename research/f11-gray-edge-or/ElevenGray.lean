import Init

/-!
# A Gray path through the Boolean cube

Prefix a forward copy with `false` and a reversed copy with `true`. At the
join the suffix is identical, so only the new coordinate changes.
-/

namespace ElevenGray

private def prepend {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b x

private def reflect {n : Nat} (i : Fin (2 ^ (n + 1))) (hi : ¬ i.val < 2 ^ n) :
    Fin (2 ^ n) :=
  ⟨2 ^ n * 2 - 1 - i.val, by
    have h := Nat.pow_succ 2 n
    omega⟩

/-- Binary reflected Gray order, starting with the all-false vertex. -/
def gray : (n : Nat) → Fin (2 ^ n) → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, i =>
    if hi : i.val < 2 ^ n then prepend false (gray n ⟨i.val, hi⟩)
    else prepend true (gray n (reflect i hi))

/-- Every Boolean vertex occurs on the path, including the unique empty vertex. -/
theorem gray_surjective (n : Nat) : Function.Surjective (gray n) := by
  induction n with
  | zero =>
    intro x
    exact ⟨⟨0, by decide⟩, funext fun t => Fin.elim0 t⟩
  | succ n ih =>
    intro x
    obtain ⟨i, hi⟩ := ih (fun t => x t.succ)
    have hx : prepend (x 0) (gray n i) = x := by
      rw [hi]
      funext t
      cases t using Fin.cases <;> rfl
    cases h : x 0 <;> rw [h] at hx
    · refine ⟨⟨i.val, by rw [Nat.pow_succ]; omega⟩, ?_⟩
      simp only [gray, i.isLt, ↓reduceDIte]
      exact hx
    · let j : Fin (2 ^ (n + 1)) := ⟨2 ^ n * 2 - 1 - i.val, by rw [Nat.pow_succ]; omega⟩
      have hj : ¬ j.val < 2 ^ n := by dsimp [j]; omega
      have hji : reflect j hj = i := by
        apply Fin.ext
        dsimp [reflect, j]
        omega
      exact ⟨j, by simp only [gray, hj, ↓reduceDIte, hji]; exact hx⟩

private theorem prepend_adjacent {n : Nat} (b : Bool) {x y : Fin n → Bool}
    (h : ∃ t, x t ≠ y t ∧ ∀ l, l ≠ t → x l = y l) :
    ∃ t, prepend b x t ≠ prepend b y t ∧
      ∀ l, l ≠ t → prepend b x l = prepend b y l := by
  obtain ⟨t, ht, hrest⟩ := h
  refine ⟨t.succ, ?_, ?_⟩
  · exact ht
  · intro l hl
    cases l using Fin.cases with
    | zero => rfl
    | succ k => exact hrest k (fun e => hl (congrArg Fin.succ e))

/-- Consecutive vertices differ in exactly one coordinate. -/
theorem gray_adjacent (n : Nat) (i j : Fin (2 ^ n)) (h : j.val = i.val + 1) :
    ∃ t, gray n i t ≠ gray n j t ∧ ∀ l, l ≠ t → gray n i l = gray n j l := by
  induction n with
  | zero => have : j.val < 1 := j.isLt; omega
  | succ n ih =>
    by_cases hi : i.val < 2 ^ n
    · by_cases hj : j.val < 2 ^ n
      · simp only [gray, hi, hj, ↓reduceDIte]
        exact prepend_adjacent false (ih ⟨i.val, hi⟩ ⟨j.val, hj⟩ h)
      · have he : reflect j hj = ⟨i.val, hi⟩ := by
          apply Fin.ext
          dsimp [reflect]
          omega
        simp only [gray, hi, hj, ↓reduceDIte, he]
        refine ⟨0, Bool.false_ne_true, ?_⟩
        intro l hl
        cases l using Fin.cases with
        | zero => exact (hl rfl).elim
        | succ k => rfl
    · have hj : ¬ j.val < 2 ^ n := by omega
      have hr : (reflect i hi).val = (reflect j hj).val + 1 := by
        have hj' := Nat.pow_succ 2 n
        dsimp [reflect]
        omega
      simp only [gray, hi, hj, ↓reduceDIte]
      obtain ⟨t, ht, he⟩ := ih (reflect j hj) (reflect i hi) hr
      exact prepend_adjacent true ⟨t, (fun e => ht e.symm), fun l hl => (he l hl).symm⟩

end ElevenGray
