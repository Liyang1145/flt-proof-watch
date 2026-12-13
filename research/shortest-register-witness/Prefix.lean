import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace PrefixSurvivor

theorem independent {A : Type} (F : List A → ℚ) (w : List A)
    (hw : F w ≠ 0)
    (hshort : ∀ v : List A, 0 < v.length → v.length < w.length → F v = 0) :
    LinearIndependent ℚ (fun i : Fin w.length => fun v : List A =>
      F (w.take (i.val + 1) ++ v)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hs i hi
  by_contra hgi
  let support := s.filter fun j => g j ≠ 0
  have hne : support.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  let m := support.max' hne
  have hm : m ∈ support := Finset.max'_mem _ _
  have hms : m ∈ s := (Finset.mem_filter.mp hm).1
  have hmg : g m ≠ 0 := (Finset.mem_filter.mp hm).2
  let suffix := w.drop (m.val + 1)
  have hmle : m.val + 1 ≤ w.length := m.isLt
  have hsum : (∑ j ∈ s, g j * F (w.take (j.val + 1) ++ suffix)) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using congrFun hs suffix
  rw [Finset.sum_eq_single m] at hsum
  · have hsplit : w.take (m.val + 1) ++ suffix = w := List.take_append_drop _ _
    rw [hsplit] at hsum
    exact (mul_ne_zero hmg hw) hsum
  · intro j hj hjm
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hjle : j ≤ m := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hj, hgj⟩)
      have hjlt : j.val < m.val := lt_of_le_of_ne hjle (fun h => hjm (Fin.ext h))
      have hl : (w.take (j.val + 1) ++ suffix).length =
          (j.val + 1) + (w.length - (m.val + 1)) := by
        simp [suffix, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt j.isLt)]
      rw [hshort _ (by omega) (by omega), mul_zero]
  · exact fun h => (h hms).elim

end PrefixSurvivor

#print axioms PrefixSurvivor.independent
