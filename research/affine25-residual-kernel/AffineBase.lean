import Std.Tactic.BVDecide
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Init.Data.List.Sort.Lemmas

set_option Elab.async false


namespace Affine25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def common (r : BitVec 25) : BitVec 30 :=
  (if (r &&& 1082401#25) = 0 then 1#30 else 0) |||
  (if (r &&& 2164802#25) = 0 then 2#30 else 0) |||
  (if (r &&& 4329604#25) = 0 then 4#30 else 0) |||
  (if (r &&& 8659208#25) = 0 then 8#30 else 0) |||
  (if (r &&& 17318416#25) = 0 then 16#30 else 0) |||
  (if (r &&& 17043521#25) = 0 then 32#30 else 0) |||
  (if (r &&& 1581186#25) = 0 then 64#30 else 0) |||
  (if (r &&& 2146564#25) = 0 then 128#30 else 0) |||
  (if (r &&& 4261384#25) = 0 then 256#30 else 0) |||
  (if (r &&& 8521776#25) = 0 then 512#30 else 0) |||
  (if (r &&& 8470657#25) = 0 then 1024#30 else 0) |||
  (if (r &&& 16909570#25) = 0 then 2048#30 else 0) |||
  (if (r &&& 1313284#25) = 0 then 4096#30 else 0) |||
  (if (r &&& 2625576#25) = 0 then 8192#30 else 0) |||
  (if (r &&& 4235344#25) = 0 then 16384#30 else 0) |||
  (if (r &&& 4720897#25) = 0 then 32768#30 else 0) |||
  (if (r &&& 8425986#25) = 0 then 65536#30 else 0) |||
  (if (r &&& 16850980#25) = 0 then 131072#30 else 0) |||
  (if (r &&& 1196104#25) = 0 then 262144#30 else 0) |||
  (if (r &&& 2360464#25) = 0 then 524288#30 else 0) |||
  (if (r &&& 2236929#25) = 0 then 1048576#30 else 0) |||
  (if (r &&& 4472866#25) = 0 then 2097152#30 else 0) |||
  (if (r &&& 8913988#25) = 0 then 4194304#30 else 0) |||
  (if (r &&& 16812168#25) = 0 then 8388608#30 else 0) |||
  (if (r &&& 1118480#25) = 0 then 16777216#30 else 0) |||
  (if (r &&& 31#25) = 0 then 33554432#30 else 0) |||
  (if (r &&& 992#25) = 0 then 67108864#30 else 0) |||
  (if (r &&& 31744#25) = 0 then 134217728#30 else 0) |||
  (if (r &&& 1015808#25) = 0 then 268435456#30 else 0) |||
  (if (r &&& 32505856#25) = 0 then 536870912#30 else 0)

def pop25 (r : BitVec 25) : BitVec 10 := r.cpop.setWidth 10
def pop30 (c : BitVec 30) : BitVec 10 := c.cpop.setWidth 10
def residual (r : BitVec 25) (b : BitVec 25) (d : BitVec 30) : BitVec 10 :=
  let c := common r
  pop25 r * pop30 c - pop25 (r &&& 8396899#25) * pop30 (c &&& 294130068#30) -
    pop25 (r &&& b) * pop30 (c &&& d)

end Affine25


namespace Affine25
open Finset
open scoped BigOperators

def rows : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
  76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,
  276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
abbrev P := Fin 25
abbrev J := Fin 30
def cols (s : Finset P) : Finset J :=
  univ.filter fun j => ∀ i ∈ s, (rows.getD i.val 0).testBit j.val = false

def ar : Finset P := {0,1,5,6,13,23}
def ac : Finset J := {2,4,7,8,12,19,23,24,28}
def rect (s : Finset P) (c : Finset J) := s ×ˢ c

def decode {n : ℕ} (x : BitVec n) : Finset (Fin n) :=
  univ.filter fun i => x.getLsbD i.val = true

def encode {n : ℕ} (s : Finset (Fin n)) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (i ∈ s))).cast List.length_ofFn

@[simp] theorem bit_encode {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (encode s).getLsbD i.val = decide (i ∈ s) := by
  rw [encode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

@[simp] theorem decode_encode {n : ℕ} (s : Finset (Fin n)) : decode (encode s) = s := by
  ext i
  simp only [decode, mem_filter, mem_univ, true_and, bit_encode, decide_eq_true_eq]

@[simp] theorem decode_and {n : ℕ} (x y : BitVec n) :
    decode (x &&& y) = decode x ∩ decode y := by
  ext i
  simp [decode]

theorem encode_decode {n : ℕ} (x : BitVec n) : encode (decode x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change (encode (decode x)).getLsbD (⟨j,hj⟩ : Fin n).val = x.getLsbD j
  rw [bit_encode]
  simp only [decode, mem_filter, mem_univ, true_and, Bool.decide_eq_true]

private theorem cp_sum {n : ℕ} (x : BitVec n) (k : ℕ) :
    x.cpopNatRec k 0 = ∑ i : Fin k, (x.getLsbD i.val).toNat := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, Fin.sum_univ_castSucc]
    simp

theorem cpop_card {n : ℕ} (x : BitVec n) : x.cpop.toNat = (decode x).card := by
  rw [BitVec.toNat_cpop, cp_sum]
  rw [decode, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x.getLsbD i.val <;> rfl

def inc (j : J) : BitVec 25 :=
  [1082401#25,2164802#25,4329604#25,8659208#25,17318416#25,17043521#25,1581186#25,2146564#25,4261384#25,8521776#25,8470657#25,16909570#25,1313284#25,2625576#25,4235344#25,4720897#25,8425986#25,16850980#25,1196104#25,2360464#25,2236929#25,4472866#25,8913988#25,16812168#25,1118480#25,31#25,992#25,31744#25,1015808#25,32505856#25].getD j.val 0

theorem inc_spec (i : P) (j : J) :
    (inc j).getLsbD i.val = (rows.getD i.val 0).testBit j.val := by
  revert i j
  decide +kernel

theorem mask_zero_iff (s : Finset P) (j : J) :
    (encode s &&& inc j) = 0 ↔ j ∈ cols s := by
  constructor
  · intro h
    simp only [cols, mem_filter, mem_univ, true_and]
    intro i hi
    have hh := congrArg (fun (x : BitVec 25) => x.getLsbD i.val) h
    simp only [BitVec.getLsbD_and, bit_encode, hi, decide_true, Bool.true_and,
      inc_spec] at hh
    exact hh.trans (by simp)
  · intro h
    simp only [cols, mem_filter, mem_univ, true_and] at h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let k : P := ⟨i,hi⟩
    change (encode s &&& inc j).getLsbD k.val = (0 : BitVec 25).getLsbD k.val
    rw [BitVec.getLsbD_and, bit_encode]
    change (decide (k ∈ s) && (inc j).getLsbD k.val) = (0#25).getLsbD k.val
    rw [BitVec.getLsbD_zero]
    by_cases hs : k ∈ s
    · simp only [hs, decide_true, Bool.true_and, inc_spec, h k hs]
    · simp only [hs, decide_false, Bool.false_and]

private theorem push_bit {n : ℕ} {p : Prop} [Decidable p] (x y : BitVec n) (i : ℕ) :
    (if p then x else y).getLsbD i = if p then x.getLsbD i else y.getLsbD i := by
  split <;> rfl

theorem common_spec (r : BitVec 25) (j : J) :
    (common r).getLsbD j.val = decide ((r &&& inc j) = 0) := by
  fin_cases j <;> simp (config := { ground := true })
    [-BitVec.getLsbD_eq_getElem, common, inc, push_bit, BitVec.getLsbD_ofNat]

theorem decode_common (s : Finset P) :
    decode (common (encode s)) = cols s := by
  ext j
  simp only [decode, mem_filter, mem_univ, true_and, common_spec,
    decide_eq_true_eq, mask_zero_iff]

end Affine25


namespace Affine25
open Finset
open scoped BigOperators

private theorem pop10_card {n : ℕ} (v : BitVec n) (h : n < 1024) :
    (v.cpop.setWidth 10).toNat = (decode v).card := by
  rw [BitVec.toNat_setWidth, cpop_card, Nat.mod_eq_of_lt (by
    have hv : (decode v).card ≤ n := by simpa using Finset.card_le_univ (decode v)
    exact lt_of_le_of_lt hv h)]

private theorem tile_mul (r : BitVec 25) (c : BitVec 30) :
    (pop25 r * pop30 c).toNat = (rect (decode r) (decode c)).card := by
  simp only [pop25, pop30, BitVec.toNat_mul, pop10_card _ (by decide : 25 < 1024),
    pop10_card _ (by decide : 30 < 1024), rect, Finset.card_product]
  apply Nat.mod_eq_of_lt
  have ha : (decode r).card ≤ 25 := by simpa using Finset.card_le_univ (decode r)
  have hb : (decode c).card ≤ 30 := by simpa using Finset.card_le_univ (decode c)
  exact lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)

private theorem decode_ar : decode 8396899#25 = ar := by decide +kernel
private theorem decode_ac : decode 294130068#30 = ac := by decide +kernel

private theorem divest {R A B : Finset (P × J)} (hAB : Disjoint A B)
    (x y z : BitVec 10) (hx : x.toNat = R.card)
    (hy : y.toNat = (A ∩ R).card) (hz : z.toNat = (B ∩ R).card) :
    (x-y-z).toNat = (R \ (A ∪ B)).card := by
  have hD : Disjoint (A ∩ R) (B ∩ R) :=
    hAB.mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (A ∩ R) ∪ (B ∩ R) ⊆ R :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have htotal := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hD] at htotal
  have hxy : y ≤ x := by rw [BitVec.le_def, hx, hy]; omega
  have hzxy : z ≤ x-y := by
    rw [BitVec.le_def, BitVec.toNat_sub_of_le hxy, hx, hy, hz]
    omega
  rw [BitVec.toNat_sub_of_le hzxy, BitVec.toNat_sub_of_le hxy, hx, hy, hz,
    Finset.card_sdiff, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hD]
  omega

theorem tile_spec (s b : Finset P) (bv : BitVec 25) (bc : BitVec 30)
    (hbv : decode bv = b) (hbc : decode bc = cols b) (hd : Disjoint ar b) :
    (residual (encode s) bv bc).toNat =
      (rect s (cols s) \ (rect ar ac ∪ rect b (cols b))).card := by
  unfold residual
  have hh : Disjoint (rect ar ac) (rect b (cols b)) :=
    Finset.disjoint_product.mpr (Or.inl hd)
  refine divest hh _ _ _ ?_ ?_ ?_
  · rw [tile_mul, decode_encode, decode_common]
  · rw [tile_mul, decode_and, decode_and, decode_ar, decode_ac, decode_encode, decode_common,
      rect, rect, rect, Finset.product_inter_product, Finset.inter_comm ar, Finset.inter_comm ac]
  · rw [tile_mul, decode_and, decode_and, hbv, hbc, decode_encode, decode_common,
      rect, rect, rect, Finset.product_inter_product, Finset.inter_comm b, Finset.inter_comm (cols b)]

end Affine25


namespace Affine25
open Finset
open scoped BigOperators

def nibble (x : BitVec 4) : ℕ :=
  #[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][x.toNat]?.getD 0

theorem nibble_ok (x : BitVec 4) : nibble x = x.cpopNatRec 4 0 := by
  revert x
  decide +kernel

def pc {n : ℕ} (x : BitVec n) : ℕ → ℕ
  | 0 => 0
  | k+1 => pc x k + nibble (x.extractLsb' (4*k) 4)

private theorem sum_pc {n : ℕ} (x : BitVec n) (k : ℕ) :
    x.cpopNatRec k 0 = ∑ i : Fin k, (x.getLsbD i.val).toNat := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, Fin.sum_univ_castSucc]
    simp

theorem pc_ok {n : ℕ} (x : BitVec n) (k : ℕ) :
    pc x k = x.cpopNatRec (4*k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pc, ih, nibble_ok, Nat.mul_succ, sum_pc, sum_pc, sum_pc, Fin.sum_univ_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt, Nat.add_comm]

def pop {n : ℕ} (x : BitVec n) : ℕ := pc x ((n+3)/4)

private theorem pc_trunc {n : ℕ} (x : BitVec n) (r : ℕ) :
    x.cpopNatRec (n+r) 0 = x.cpopNatRec n 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, BitVec.cpopNatRec_succ, BitVec.getLsbD_of_ge x (n+r) (by omega)]
    exact ih

theorem pop_card {n : ℕ} (x : BitVec n) : pop x = (decode x).card := by
  rw [pop, pc_ok]
  have hh : 4*((n+3)/4) = n + (4*((n+3)/4)-n) := by omega
  rw [hh, pc_trunc, ← BitVec.toNat_cpop, cpop_card]

end Affine25


namespace Affine25
open Finset
set_option maxHeartbeats 300000

def ins (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if y ≤ x then x::y::ys else y::ins x ys

def sortDesc : List ℕ → List ℕ
  | [] => []
  | x::xs => ins x (sortDesc xs)

private theorem ins_perm (x : ℕ) (l : List ℕ) : (ins x l).Perm (x::l) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [ins]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private theorem ins_sorted (x : ℕ) (l : List ℕ)
    (h : l.Pairwise fun a b => b ≤ a) : (ins x l).Pairwise fun a b => b ≤ a := by
  induction l with
  | nil => simp [ins]
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.pairwise_cons.mp h
    rw [ins]
    split
    · rename_i hxy
      apply List.pairwise_cons.mpr
      refine ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact (hy z hz).trans hxy
    · rename_i hxy
      apply List.pairwise_cons.mpr
      refine ⟨fun z hz => ?_, ih hys⟩
      rcases List.mem_cons.mp ((ins_perm x ys).mem_iff.mp hz) with rfl | hz
      · exact Nat.le_of_lt (Nat.lt_of_not_ge hxy)
      · exact hy z hz

theorem sort_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact (ins_perm x (sortDesc xs)).trans (ih.cons x)

theorem sort_ok (l : List ℕ) : (sortDesc l).Pairwise fun a b => b ≤ a := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact ins_sorted x (sortDesc xs) ih

def quantile (k : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => decide ((k+1)*x ≤ 52) && quantile (k+1) xs

theorem quantile_sound {k m : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (fun x y => y ≤ x))
    (hbase : k*m ≤ 52) (h : quantile k xs = true) :
      (k + xs.countP (fun a => decide (m ≤ a))) * m ≤ 52 := by
  induction xs generalizing k with
  | nil => simpa using hbase
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hs
    change (decide ((k+1)*x ≤ 52) && quantile (k+1) xs) = true at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    have h₁' : (k+1)*x ≤ 52 := of_decide_eq_true h₁
    rw [List.countP_cons]
    by_cases hm : m ≤ x
    · have hb : (k+1)*m ≤ 52 := (Nat.mul_le_mul_left (k+1) hm).trans h₁'
      have hi := ih hs hb h₂
      simp only [hm, decide_true, ite_true]
      rw [← Nat.add_assoc, Nat.add_right_comm k _ 1]
      exact hi
    · have h0 : xs.countP (fun a => decide (m ≤ a)) = 0 := by
        rw [List.countP_eq_length_filter]
        suffices hh : (xs.filter (fun a => decide (m ≤ a))) = [] by rw [hh]; rfl
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨ham,hh⟩ := List.mem_filter.mp ha
        exact hm ((of_decide_eq_true hh).trans (hx a ham))
      have hf : decide (m ≤ x) = false := decide_eq_false hm
      rw [h0,hf]
      exact hbase

def capFast (r : BitVec 25) (C : BitVec 30) (rs : List (Fin 25)) : Bool :=
  let k := pop r
  decide (k * pop C ≤ 52) &&
    quantile k (sortDesc (rs.map fun i => pop (C &&& ~~~(BitVec.ofNat 30 (rows.getD i.val 0)))))


theorem capFast_sound (r : BitVec 25) (C : BitVec 30) (rs : List (Fin 25))
    (h : capFast r C rs = true) (m : ℕ) (hm : m ≤ pop C) :
    (pop r + (rs.filter (fun i => decide (m ≤ pop (C &&& ~~~(BitVec.ofNat 30 (rows.getD i.val 0)))))).length) * m ≤ 52 := by
  let xs := rs.map fun i => pop (C &&& ~~~(BitVec.ofNat 30 (rows.getD i.val 0)))
  obtain ⟨hbase,hq⟩ := Bool.and_eq_true_iff.mp h
  have hb : pop r * pop C ≤ 52 := of_decide_eq_true hbase
  have hsort := quantile_sound (sort_ok xs) ((Nat.mul_le_mul_left _ hm).trans hb) hq
  have hc := (sort_perm xs).countP_eq (fun a => decide (m ≤ a))
  rw [hc, List.countP_map, List.countP_eq_length_filter] at hsort
  exact hsort

end Affine25


namespace Affine25
open Finset
open scoped BigOperators
set_option maxHeartbeats 900000

def rowMask (i : P) : BitVec 25 := BitVec.ofNat 25 (2^i.val)

def zeros (i : P) : BitVec 30 :=
  ~~~(BitVec.ofNat 30 (rows.getD i.val 0))

theorem decode_rowMask (i : P) : decode (rowMask i) = {i} := by
  ext j
  simp only [decode, mem_filter, mem_univ, true_and, rowMask, BitVec.getLsbD_ofNat,
    Bool.and_eq_true, decide_eq_true_eq, j.isLt, Nat.testBit_two_pow, mem_singleton]
  exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩

theorem decode_or {n : ℕ} (x y : BitVec n) :
    decode (x ||| y) = decode x ∪ decode y := by
  ext i
  simp [decode]

theorem cols_insert (i : P) (s : Finset P) :
    cols (insert i s) = cols s ∩ decode (zeros i) := by
  ext j
  simp only [cols, decode, mem_filter, mem_univ, true_and, mem_inter, zeros,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, j.isLt, decide_true, Bool.true_and, Bool.not_eq_true']
  constructor
  · intro h
    exact ⟨fun k hk => h k (mem_insert_of_mem hk), h i (mem_insert_self i s)⟩
  · rintro ⟨hs, hi⟩ k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hi
    · exact hs k hk

def capCheck (r : BitVec 25) (C : BitVec 30) (rs : List P) : Bool :=
  capFast r C rs

def choices : List (BitVec 25 × BitVec 30) :=
  [(132#25, 959834939#30), (260#25, 951936883#30), (516#25, 967634539#30), (2052#25, 893218169#30), (16388#25, 899279723#30), (262148#25, 764800851#30)]

def leafCheck (r : BitVec 25) : Bool :=
  if (r &&& inc 22) = 0 then true else
    choices.all fun pr => decide (residual r pr.1 pr.2 ≤ 52)

def search (r : BitVec 25) (C : BitVec 30) : List P → Bool
  | [] => leafCheck r
  | i::rs =>
    if capCheck r C (i::rs) then true
    else search r C rs && search (r ||| rowMask i) (C &&& zeros i) rs

end Affine25

namespace Affine25
open Finset
set_option maxHeartbeats 300000

theorem cols_anti {s t : Finset P} (h : s ⊆ t) : cols t ⊆ cols s := by
  intro j hj
  simp only [cols, mem_filter, mem_univ, true_and] at *
  exact fun i hi => hj i (h hi)

theorem cap_sound {r : BitVec 25} {C : BitVec 30} {rs : List P} {t : Finset P}
    (hC : decode C = cols (decode r))
    (hsmall : decode r ⊆ t) (hbig : t ⊆ decode r ∪ rs.toFinset)
    (h : capCheck r C rs = true) :
    (rect t (cols t)).card ≤ 52 := by
  let m := (cols t).card
  let f (i : P) := decide (m ≤ pop (C &&& zeros i))
  have hc : m ≤ pop C := by
    rw [pop_card,hC]
    exact card_le_card (cols_anti hsmall)
  have hh : (pop r + (rs.filter f).length) * m ≤ 52 := capFast_sound r C rs h m hc
  have hsub : t \ decode r ⊆ (rs.filter f).toFinset := by
    intro i hi
    obtain ⟨hit, hir⟩ := mem_sdiff.mp hi
    have his := mem_union.mp (hbig hit)
    simp only [List.mem_toFinset] at his
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨his.resolve_left hir, ?_⟩
    simp only [f, decide_eq_true_eq, pop_card, decode_and, hC]
    apply card_le_card
    rw [← cols_insert]
    apply cols_anti
    exact insert_subset hit hsmall
  have hrow := (card_le_card hsub).trans (List.toFinset_card_le (rs.filter f))
  have hcard := card_sdiff_add_card_eq_card hsmall
  rw [rect, card_product]
  have ht : t.card ≤ pop r + (rs.filter f).length := by
    rw [pop_card, ← hcard]
    rw [Nat.add_comm (decode r).card]
    exact Nat.add_le_add_right hrow _
  exact (Nat.mul_le_mul_right m ht).trans hh


theorem search_sound (B : Finset P) (bv : BitVec 25) (bc : BitVec 30)
    (hbv : decode bv = B) (hbc : decode bc = cols B) (hd : Disjoint ar B)
    (hchoice : (bv,bc) ∈ choices) (t : Finset P) (ht : 22 ∉ cols t) :
    ∀ (rs : List P) (r : BitVec 25) (C : BitVec 30),
      decode C = cols (decode r) → decode r ⊆ t → t ⊆ decode r ∪ rs.toFinset →
      search r C rs = true →
      (rect t (cols t) \ (rect ar ac ∪ rect B (cols B))).card ≤ 52 := by
  intro rs
  induction rs with
  | nil =>
    intro r C _ hsmall hbig h
    have hrt : decode r = t := le_antisymm hsmall (by simpa using hbig)
    have hrr : encode t = r := by rw [← hrt, encode_decode]
    have hn : r &&& inc 22 ≠ 0 := by
      rw [← hrr]
      exact fun hf => ht ((mask_zero_iff t 22).mp hf)
    simp only [search, leafCheck, hn, ite_false] at h
    have hb := List.all_eq_true.mp h (bv,bc) hchoice
    have hnum : residual (encode t) bv bc ≤ 52 := by
      rw [hrr]
      simpa only [decide_eq_true_eq] using hb
    rw [BitVec.le_def, tile_spec t B _ _ hbv hbc hd] at hnum
    exact hnum
  | cons i rs ih =>
    intro r C hC hsmall hbig h
    by_cases hc : capCheck r C (i::rs) = true
    · exact (card_le_card sdiff_subset).trans (cap_sound hC hsmall hbig hc)
    · have hc' : capCheck r C (i::rs) = false := Bool.eq_false_of_not_eq_true hc
      rw [search, hc'] at h
      change (search r C rs && search (r ||| rowMask i) (C &&& zeros i) rs) = true at h
      have hab := Bool.and_eq_true_iff.mp h
      by_cases hit : i ∈ t
      · have hrr : decode (r ||| rowMask i) = insert i (decode r) := by
          rw [decode_or, decode_rowMask]; ext j; simp
        apply ih (r ||| rowMask i) (C &&& zeros i) ?_ ?_ ?_ hab.2
        · rw [decode_and, hrr, hC, cols_insert]
        · rw [hrr]; exact insert_subset hit hsmall
        · rw [hrr]
          intro j hj
          rcases mem_union.mp (hbig hj) with hjr | hjrs
          · exact mem_union_left _ (mem_insert_of_mem hjr)
          · rcases List.mem_cons.mp (List.mem_toFinset.mp hjrs) with he | hm
            · subst j; exact mem_union_left _ (mem_insert_self _ _)
            · exact mem_union_right _ (List.mem_toFinset.mpr hm)
      · apply ih r C hC hsmall ?_ hab.1
        intro j hj
        rcases mem_union.mp (hbig hj) with hjr | hjrs
        · exact mem_union_left _ hjr
        · rcases List.mem_cons.mp (List.mem_toFinset.mp hjrs) with he | hm
          · exact (hit (he ▸ hj)).elim
          · exact mem_union_right _ (List.mem_toFinset.mpr hm)



end Affine25

namespace Affine25
theorem stitch (r : BitVec 25) (C : BitVec 30) (i : P) (rs : List P)
    (hl : search r C rs = true)
    (hr : search (r ||| rowMask i) (C &&& zeros i) rs = true) :
    search r C (i::rs) = true := by
  simp [search, hl, hr]

end Affine25


namespace Affine25
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def allRows : List P := [0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,20,21,22,23,24]
def remaining (n : Nat) : List P := allRows.drop n

abbrev CheckChunk (r c i : Nat) : Prop :=
  search (BitVec.ofNat 25 r) (BitVec.ofNat 30 c) (remaining i) = true

macro "rect_leaf" name:ident r:num c:num d:num : command =>
  `(theorem $name : CheckChunk $r $c $d := by decide +kernel)

macro "rect_fork" name:ident r:num c:num d:num i:num e:num l:ident h:ident : command =>
  `(theorem $name : CheckChunk $r $c $d := by
    exact stitch (BitVec.ofNat 25 $r) (BitVec.ofNat 30 $c) $i (remaining $e) $l $h)


end Affine25
