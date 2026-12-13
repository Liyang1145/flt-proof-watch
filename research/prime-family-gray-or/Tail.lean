import Edge
import Block
import ElevenGray

/-! One inequality per consecutive edge of a complete Gray block. -/
namespace GrayTail
open RankLinear

variable {K : Type*} [Field K]

private def start (s m : ℕ) (j : Fin (2^m/(s+1))) (i : Fin s) : Fin m → Bool :=
  ElevenGray.gray m (GrayBlock.full s (2^m) j i.castSucc)

private def finish (s m : ℕ) (j : Fin (2^m/(s+1))) (i : Fin s) : Fin m → Bool :=
  ElevenGray.gray m (GrayBlock.full s (2^m) j i.succ)

private theorem neighbors (s m : ℕ) (j : Fin (2^m/(s+1))) (i : Fin s) :
    ∃ t, start s m j i t ≠ finish s m j i t ∧
      ∀ l, l ≠ t → start s m j i l = finish s m j i l :=
  ElevenGray.gray_adjacent m _ _ (GrayBlock.full_succ_val _ _ _ _)

private noncomputable def coord (s m : ℕ) (j : Fin (2^m/(s+1))) (i : Fin s) : Fin m :=
  (neighbors s m j i).choose

private theorem coord_spec (s m : ℕ) (j : Fin (2^m/(s+1))) (i : Fin s) :
    start s m j i (coord s m j i) ≠ finish s m j i (coord s m j i) ∧
      ∀ l, l ≠ coord s m j i → start s m j i l = finish s m j i l :=
  (neighbors s m j i).choose_spec

/-- Spend one query per directed edge, and a literal query for each leftover position. -/
noncomputable def points (s m : ℕ) (rho : K) : Fin (GrayBlock.budget s (2^m)) → Fin m → K :=
  Fin.append
    (fun k : Fin (s*(2^m/(s+1))) =>
      let (i,j) := (finProdFinEquiv.symm k : Fin s × Fin (2^m/(s+1)))
      GrayEdge.edge (1-rho)⁻¹ (start s m j i) (coord s m j i))
    (fun k : Fin (2^m%(s+1)) => GrayEdge.point (ElevenGray.gray m (GrayBlock.last s (2^m) k)))

/-- A vanishing edge sequence stays in one multiplicative orbit. -/
theorem block_zero {s : ℕ} (rho : K) (valid : K → Prop)
    (forbidden : ∀ x : K, x ≠ 0 → ∃ i : Fin (s+1), ¬ valid (rho^i.val*x))
    (d : Fin (s+1) → K) (hv : ∀ i, valid (d i))
    (hrel : ∀ i : Fin s, d i.succ = rho*d i.castSucc) :
    ∀ i, d i = 0 := by
  have hp (i : Fin (s+1)) : d i = rho^i.val*d 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [hrel i, ih]
      change rho*(rho^i.val*d 0) = rho^(i.val+1)*d 0
      rw [pow_succ]
      ring
  have h0 : d 0 = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := forbidden _ hn
    exact hi (hp i ▸ hv i)
  intro i
  rw [hp, h0, mul_zero]

/-- The Gray query family has trivial kernel among permitted counts. -/
theorem bounded_kernel (s m : ℕ) (rho : K) (hne : rho ≠ 1) (valid : K → Prop)
    (forbidden : ∀ x : K, x ≠ 0 → ∃ i : Fin (s+1), ¬ valid (rho^i.val*x))
    (c : Table K m) (hv : ∀ x, valid (c x))
    (h : ∀ i, eval (points s m rho i) c = 0) : c = 0 := by
  funext x
  obtain ⟨j,rfl⟩ := ElevenGray.gray_surjective m x
  rcases GrayBlock.cover s (2^m) j with ⟨g,i,rfl⟩ | ⟨i,rfl⟩
  · let d (k : Fin (s+1)) := c (ElevenGray.gray m (GrayBlock.full s (2^m) g k))
    have hd (k : Fin s) : d k.succ = rho*d k.castSucc := by
      have hz := h (Fin.castAdd (2^m%(s+1)) (finProdFinEquiv (k,g)))
      have hz' : eval (GrayEdge.edge (1-rho)⁻¹ (start s m g k) (coord s m g k)) c = 0 := by
        simpa only [points, Fin.append_left, Equiv.symm_apply_apply] using hz
      exact (GrayEdge.eval_edge_eq_zero_iff rho hne
        (coord_spec s m g k).1 (coord_spec s m g k).2 c).mp hz'
    exact block_zero rho valid forbidden d (fun _ => hv _) hd i
  · have hz := h (Fin.natAdd (s*(2^m/(s+1))) i)
    simpa only [points, Fin.append_right, GrayEdge.eval_point, Pi.zero_apply] using hz

end GrayTail
