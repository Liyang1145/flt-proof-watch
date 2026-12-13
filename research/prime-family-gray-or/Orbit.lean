import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace GrayPrime

theorem power_size (a : ℕ) (ha : 3 ≤ a) :
    (2^a+3) % 8 = 3 ∧ (2^a+3) % 4 = 3 ∧ 2 < 2^a+3 ∧
      2 * ((2^a+3-1)/2) = 2^a+3-1 := by
  obtain ⟨b,rfl⟩ : ∃ b, a = 3+b := ⟨a-3, by omega⟩
  rw [pow_add]
  norm_num
  omega

private theorem val_neg_cast_small (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (-1 : ZMod p).val = p-1 ∧ (-2 : ZMod p).val = p-2 := by
  have h1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h2 : (2 : ZMod p).val = 2 := by
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt hp]
  let _ : NeZero (1 : ZMod p) := ⟨one_ne_zero⟩
  let _ : NeZero (2 : ZMod p) := ⟨fun h => by rw [h, ZMod.val_zero] at h2; omega⟩
  constructor
  · rw [ZMod.val_neg_of_ne_zero, h1]
  · rw [ZMod.val_neg_of_ne_zero, h2]

/-- In a prime field with p = 2^a+3, the two residues outside the count interval
meet the two square cosets. One fixed multiplier cycles through each coset. -/
theorem two_residue_orbit (p a : ℕ) [Fact p.Prime] (hp : p=2^a+3) (ha : 3≤a) :
    ∃ rho : ZMod p, rho ≠ 1 ∧ ∀ x : ZMod p, x ≠ 0 →
      ∃ i : Fin ((p-1)/2), 2^a < (rho^i.val * x).val := by
  obtain ⟨h8,h4,hp2,hsize⟩ := power_size a ha
  rw [← hp] at h8 h4 hp2 hsize
  have hneg1 : ¬ IsSquare (-1 : ZMod p) :=
    fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) h4
  have hneg2 : IsSquare (-2 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (Or.inr h8)
  let L := (p-1)/2
  have hL : 2*L = p-1 := hsize
  have hL0 : 0 < L := by omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have horder : orderOf g = p-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card,
      ZMod.card]
  let rho : ZMod p := (g : ZMod p)^2
  have hperiod : rho^L=1 := by
    have hgg : g^(2*L)=1 := by rw [hL, ← horder, pow_orderOf_eq_one]
    simpa [rho, pow_mul] using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hgg
  have hrho : rho ≠ 1 := by
    intro hh
    have hgg : g^2 = 1 := Units.ext (by simpa [rho] using hh)
    have hd := orderOf_dvd_of_pow_eq_one hgg
    rw [horder] at hd
    have hh2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hpow : 8 ≤ 2^a := by exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    omega
  have pow_sq {y : ZMod p} (hy : y ≠ 0) (hys : IsSquare y) :
      ∃ i : Fin L, rho^i.val = y := by
    obtain ⟨w,hw⟩ := hys
    have hw0 : w≠0 := by intro h0; simp [h0] at hw; exact hy hw
    let wu := Units.mk0 w hw0
    obtain ⟨j,hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg wu)
    have hjw : (g : ZMod p)^j = w := by
      simpa [wu] using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hj
    refine ⟨⟨j%L,Nat.mod_lt _ hL0⟩, ?_⟩
    change rho^(j%L) = y
    have hpow : rho^(j%L) = rho^j := by
      conv_rhs => rw [← Nat.mod_add_div j L, pow_add, pow_mul, hperiod, one_pow, mul_one]
    rw [hpow]
    change ((g : ZMod p)^2)^j = y
    rw [← pow_mul, Nat.mul_comm, pow_mul, hjw, pow_two, ← hw]
  have hval := val_neg_cast_small p hp2
  refine ⟨rho,hrho,fun x hx => ?_⟩
  by_cases hs : IsSquare x
  · have hnx : (-2 : ZMod p) ≠ 0 := by
      intro hzero
      rw [hzero,ZMod.val_zero] at hval
      omega
    have hn : (-2 : ZMod p)/x ≠ 0 := div_ne_zero hnx hx
    obtain ⟨i,hi⟩ := pow_sq hn (hneg2.div hs)
    refine ⟨i,?_⟩
    rw [hi, div_mul_cancel₀ _ hx, hval.2]
    omega
  · have hsx : IsSquare (-x) := by
      apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx)).mp
      rw [← neg_one_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hneg1,
        quadraticChar_neg_one_iff_not_isSquare.mpr hs]
      decide
    have hn : (-x)⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hx)
    obtain ⟨i,hi⟩ := pow_sq hn hsx.inv
    refine ⟨i,?_⟩
    rw [hi, inv_neg, neg_mul, inv_mul_cancel₀ hx, hval.1]
    omega

end GrayPrime
