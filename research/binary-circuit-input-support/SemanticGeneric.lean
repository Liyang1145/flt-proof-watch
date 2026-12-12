import Mathlib.Data.List.GetD

set_option autoImplicit false

universe u
variable {G : Type u}

theorem append_same_bit_agreement (P : ℕ → Prop) (x y : List Bool) (b : Bool)
    (hlen : x.length = y.length)
    (hagree : ∀ i, P i → x.getD i false = y.getD i false) :
    ∀ i, P i → (x ++ [b]).getD i false = (y ++ [b]).getD i false := by
  intro i hi
  by_cases hin : i < x.length
  · rw [List.getD_append _ _ _ _ hin, List.getD_append _ _ _ _ (hlen ▸ hin)]
    exact hagree i hi
  · have hge := Nat.le_of_not_gt hin
    rw [List.getD_append_right _ _ _ _ hge,
      List.getD_append_right _ _ _ _ (hlen ▸ hge), hlen]

theorem fold_preserves_pointer_agreement
    (left right : G → ℕ) (op : G → Bool → Bool → Bool) (P : ℕ → Prop)
    (gates : List G) (x y : List Bool)
    (hlen : x.length = y.length)
    (hgates : ∀ g ∈ gates, P (left g) ∧ P (right g))
    (hagree : ∀ i, P i → x.getD i false = y.getD i false) :
    ∀ i, P i →
      (gates.foldl (fun w g => w ++ [op g (w.getD (left g) false) (w.getD (right g) false)]) x).getD i false =
      (gates.foldl (fun w g => w ++ [op g (w.getD (left g) false) (w.getD (right g) false)]) y).getD i false := by
  induction gates generalizing x y with
  | nil => exact hagree
  | cons g gs ih =>
    obtain ⟨hl, hr⟩ := hgates g List.mem_cons_self
    simp only [List.foldl_cons, hagree _ hl, hagree _ hr]
    apply ih
    · simp [hlen]
    · intro g' hg'
      exact hgates g' (List.mem_cons_of_mem g hg')
    · exact append_same_bit_agreement P x y _ hlen hagree

#print axioms fold_preserves_pointer_agreement
