import PEqualNP.Defs.BinaryCircuit

open PEqualNP.MetaComplexity

/-- The best universal bound for syntactic input coverage is exactly the smaller
of the input count and twice the number of gates plus one. -/
theorem sharp_input_cover (m R : ℕ) :
    ∃ C : BinaryCircuit, C.size = m ∧
      ∀ S : Finset (Fin R), (∀ i : Fin R, C.output = i.val → i ∈ S) →
        (∀ g ∈ C.gates, ∀ i : Fin R, (g.left = i.val ∨ g.right = i.val) → i ∈ S) →
        min R (2 * m + 1) ≤ S.card := by
  let gate (j : ℕ) : BinaryGate := ⟨Bool.and, 2 * j, 2 * j + 1⟩
  refine ⟨⟨(List.range m).map gate, 2 * m⟩, by simp [BinaryCircuit.size], ?_⟩
  intro S ho hg
  have hsub : Finset.range (min R (2 * m + 1)) ⊆ S.image Fin.val := by
    intro j hj
    rw [Finset.mem_range] at hj
    let i : Fin R := ⟨j, by omega⟩
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    by_cases h : j = 2 * m
    · exact ho i h.symm
    · apply hg (gate (j / 2))
      · exact List.mem_map.mpr ⟨j / 2, List.mem_range.mpr (by omega), rfl⟩
      · change 2 * (j / 2) = j ∨ 2 * (j / 2) + 1 = j
        omega
  simpa using (Finset.card_le_card hsub).trans Finset.card_image_le

#print axioms sharp_input_cover
