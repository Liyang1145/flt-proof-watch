import Orbit
import Tail
import OverlapFamily

/-!
# Exact multilinear OR query complexity over primes of the form 2^a+3

Pack the leading a coordinates into counts 0..2^a. Each complete Gray segment
has (p-1)/2 vertices and one fewer directed edge. Zero edges would propagate
a nonzero count around a multiplicative square coset. Each coset contains
one of the two forbidden residues, so the all-zero answers force an empty
table. The Chevalley--Warning lower bound also applies to adaptive queries.
-/
namespace GrayPrime
open RankLinear PairOR

/-- The sharp query count, rounded up. -/
def cost (p n : ℕ) : ℕ := (2^n+((p-1)-1))/(p-1)

theorem cost_le_iff {p n q : ℕ} (h : 1 < p) :
    cost p n ≤ q ↔ 2^n ≤ q*(p-1) :=
  ceiling_budget_iff _ _ (Nat.sub_pos_of_lt h)

private theorem accounting {p a : ℕ} (hp : p=2^a+3) (ha : 3≤a) :
    let s := ((p-1)/2)-1
    s+1=(p-1)/2 ∧ p-1=2*(s+1) ∧ 2^a=2*s := by
  obtain ⟨_,_,hp2,hs⟩ := power_size a ha
  rw [← hp] at hp2 hs
  dsimp
  omega

private theorem budget_eq_cost {p a : ℕ} (hp : p=2^a+3) (ha : 3≤a) (m : ℕ) :
    GrayBlock.budget ((p-1)/2-1) (2^m) = cost p (m+a) := by
  let s := ((p-1)/2)-1
  have h : 1 < p := by
    rw [hp]
    exact (by decide : 1 < 3).trans_le (Nat.le_add_left 3 (2^a))
  obtain ⟨_,hden,hcount⟩ := accounting hp ha
  change p-1=2*(s+1) at hden
  change 2^a=2*s at hcount
  have ht (q : ℕ) : GrayBlock.budget s (2^m)≤q ↔ cost p (m+a)≤q := by
    rw [GrayBlock.budget_le_iff, cost_le_iff h, pow_add, hcount, hden]
    have e₁ : 2^m*(2*s)=2*(s*2^m) := by ring
    have e₂ : q*(2*(s+1))=2*(q*(s+1)) := by ring
    rw [e₁,e₂]
    omega
  change GrayBlock.budget s (2^m)=cost p (m+a)
  exact Nat.le_antisymm ((ht _).mpr le_rfl) ((ht _).mp le_rfl)

/-- An optimal nonadaptive family made of genuine multilinear evaluations. -/
theorem exists_optimal_family {p a : ℕ} [Fact p.Prime] (hp : p=2^a+3) (ha : 3≤a) (n : ℕ) :
    ∃ z : Fin (cost p n) → Fin n → ZMod p, IsDetector z := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hchar : 2^a < p := by omega
  by_cases hn : n ≤ a
  · have hpow : 2^n≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
    have hcap : 2^n≤p-1 := by omega
    have hone : cost p n=1 := by
      apply Nat.le_antisymm
      · apply (cost_le_iff hp1).mpr
        simpa only [Nat.one_mul] using hcap
      · by_contra! h
        have hz : cost p n≤0 := by omega
        have hh := (cost_le_iff hp1).mp hz
        simp at hh
    have hsmall : 2^n≤cost p n*1*2^a := by simpa [hone] using hpow
    exact RankGreedy.block_fixed_queries_of_budget
      (K := ZMod p) (p := p) (d := 1) (by simp) hchar hsmall
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+a := ⟨n-a,by omega⟩
    let s := (p-1)/2-1
    have hs : s+1=(p-1)/2 := (accounting hp ha).1
    obtain ⟨rho,hrho,horbit⟩ := two_residue_orbit p a hp ha
    rw [← budget_eq_cost hp ha m]
    refine ⟨fun i => RankBlock.pad (GrayTail.points s m rho i) a, ?_⟩
    intro A
    let c : Table (ZMod p) m := fun u => (RankBlock.count a A u : ZMod p)
    rw [← RankBlock.pack_ne_zero_iff hchar]
    simp_rw [RankBlock.interpolate_pad hchar]
    constructor
    · rintro ⟨i,hi⟩ hc
      change c=0 at hc
      apply hi
      change (1/2 : ZMod p)^a * eval (GrayTail.points s m rho i) c = 0
      rw [hc,map_zero,mul_zero]
    · intro hc
      change c≠0 at hc
      have hvalid (u : Fin m → Bool) : (c u).val≤2^a := by
        have hc' := RankBlock.count_le a A u
        change ((RankBlock.count a A u : ZMod p)).val≤2^a
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hc'.trans_lt hchar)]
        exact hc'
      have hforbidden (x : ZMod p) (hx : x≠0) :
          ∃ i : Fin (s+1), ¬ (rho^i.val*x).val≤2^a := by
        obtain ⟨i,hi⟩ := horbit x hx
        exact ⟨Fin.cast hs.symm i,by exact Nat.not_le_of_lt hi⟩
      have hne := not_forall.mp (mt
        (GrayTail.bounded_kernel s m rho hrho (fun x => x.val≤2^a) hforbidden c hvalid) hc)
      obtain ⟨i,hi⟩ := hne
      have hv2 : (2 : ZMod p)≠0 := by
        intro hz
        have hv : (2 : ZMod p).val=2 := by
          rw [ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega)]
        rw [hz,ZMod.val_zero] at hv
        omega
      exact ⟨i,mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero hv2)) hi⟩

/-- Even an adaptive deterministic evaluator needs the same worst-case budget. -/
theorem adaptive_iff {p a : ℕ} [Fact p.Prime] (hp : p=2^a+3) (ha : 3≤a) (n q : ℕ) :
    (∃ T : Tree (ZMod p) (Fin n → Bool), T.Correct ∧ T.UsesOnly Tree.IsMLERow ∧
      ∀ A, (T.queries A).length ≤ q) ↔ cost p n≤q := by
  constructor
  · rintro ⟨T,hc,_,hq⟩
    have h := T.or_budget (p := p) (d := 1) (by simp) hc hq
    exact (cost_le_iff (Fact.out : p.Prime).one_lt).mpr (by simpa using h)
  · intro h
    obtain ⟨z,hz⟩ := exists_optimal_family hp ha n
    exact hz.tree h

theorem fixed_iff {p a : ℕ} [Fact p.Prime] (hp : p=2^a+3) (ha : 3≤a) (n q : ℕ) :
    (∃ z : Fin q → Fin n → ZMod p, IsDetector z) ↔ cost p n≤q := by
  constructor
  · rintro ⟨z,hz⟩
    exact (adaptive_iff hp ha n q).mp (hz.tree le_rfl)
  · intro h
    obtain ⟨z,hz⟩ := exists_optimal_family hp ha n
    exact hz.weaken h

end GrayPrime
