import OverlapAnchor
import OverlapPack
import OverlapBudget
import OverlapFamily

namespace OverlapOR
open PairOR RankLinear OverlapBudget

private theorem two_nonzero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  have hp : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm
  have hz : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hp.not_ge (Nat.le_of_dvd (by decide) hd)
  simpa only [map_ofNat, map_zero] using (algebraMap (ZMod p) K).injective.ne hz

/-- An optimal family at the ceiling budget. Its query points are fixed in advance. -/
theorem exists_optimal_family {p s b r : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    (hcard : Fintype.card K = p ^ (2^s)) (hgap : p-1 = 2^(b+r)-2^b) (hr : 0<r) (n : ℕ) :
    ∃ z : Fin (cost p s n) → Fin n → K, IsDetector z := by
  have hp : p.Prime := Fact.out
  have hcpos : 0 < 2^s * (p-1) := Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hp.one_lt)
  by_cases hp2 : p = 2
  · subst p
    apply (RankGreedy.block_fixed_iff_budget (k := 0) hcard rfl).mpr
    have h := (ceiling_budget_iff (2^n) (cost 2 s n) hcpos).mp le_rfl
    simpa only [Nat.mul_assoc] using h
  obtain ⟨_, _, alg, _⟩ := extension_of_card hcard
  let : Algebra (ZMod p) K := alg
  let : NeZero (2 : K) := ⟨two_nonzero hp2⟩
  have hc : Fintype.card K = Fintype.card (ZMod p) ^ (2^s) := by simpa only [ZMod.card] using hcard
  induction n using Nat.strong_induction_on
  next n ih =>
    by_cases hn : n < b+r+s
    · rw [cost_one hgap hr hn]
      exact RankGreedy.block_fixed_queries_of_budget hcard (half_lt hgap hr)
        (by simpa using pow_le_half hn)
    · obtain ⟨m, hm, hnm⟩ : ∃ m, s ≤ m ∧ n = m+(b+r) :=
        ⟨n-(b+r), by omega, by omega⟩
      subst n
      rw [cost_step hp hgap hm]
      obtain ⟨z, hz⟩ := ih (m+b) (by omega)
      have hs : 2^m ≤ 2^(m-s) * 2^s := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      obtain ⟨w, hw⟩ := RankGreedy.separating_queries (F := ZMod p) hc hs
      refine ⟨Fin.append (fun i => OverlapAnchor.extend (0 : K) (z i) r)
        (fun j => RankBlock.pad (w j) (b+r)), ?_⟩
      apply isDetector_append
      intro A ha hb
      have hzero : ∀ x, OverlapAnchor.restrict A x = false := by
        apply (isDetector_iff z).mp hz
        intro i
        rw [← OverlapAnchor.interpolate_extend]
        exact ha i
      let packed : Table (ZMod p) m := fun x => (RankBlock.count (b+r) A x : ZMod p)
      have hv : ∀ i, eval (w i) packed = 0 := by
        intro i
        have he := hb i
        rw [OverlapPack.interpolate_pad (p := p)] at he
        apply (mul_eq_zero.mp he).resolve_left
        exact pow_ne_zero _ (div_ne_zero one_ne_zero (NeZero.ne _))
      exact OverlapPack.zero_of_packed_zero hgap.symm.le hzero (fun x => congrFun (hw packed hv) x)

/-- Exact adaptive evaluation complexity when one full block minus its anchor
has size p-1, and the extension degree is a power of two. -/
theorem adaptive_iff_ceiling {p s b r n q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    (hcard : Fintype.card K = p^(2^s))
    (hgap : p-1 = 2^(b+r)-2^b) (hr : 0<r) :
    (∃ T : Tree K (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ cost p s n ≤ q := by
  constructor
  · rintro ⟨T, hc, _, hq⟩
    have hpos : 0 < 2^s*(p-1) :=
      Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    apply (ceiling_budget_iff _ _ hpos).mpr
    simpa only [Nat.mul_assoc] using T.or_budget hcard hc hq
  · intro hq
    obtain ⟨z,hz⟩ := exists_optimal_family hcard hgap hr n
    exact hz.tree hq

theorem fixed_iff_ceiling {p s b r n q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    (hcard : Fintype.card K = p^(2^s))
    (hgap : p-1 = 2^(b+r)-2^b) (hr : 0<r) :
    (∃ z : Fin q → Fin n → K, IsDetector z) ↔ cost p s n ≤ q := by
  constructor
  · rintro ⟨z,hz⟩
    exact (adaptive_iff_ceiling hcard hgap hr).mp (hz.tree le_rfl)
  · intro hq
    obtain ⟨z,hz⟩ := exists_optimal_family hcard hgap hr n
    exact hz.weaken hq

end OverlapOR
