import PEqualNP.Defs.CircuitLowerBounds
import KarpArithmetic
import Mathlib.Data.Nat.Size

set_option autoImplicit false
namespace KarpLength
open PEqualNP.CircuitLowerBounds (encodeNat encodeList)

/-- Exact length of the self-delimiting binary encoder. -/
theorem encodeNat_length (n : Nat) : (encodeNat n).length = 2*n.size+1 := by
  have h (bs : List Bool) : (bs.flatMap fun b => [true,b]).length = 2*bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp [ih]
      omega
  simp [encodeNat, h, Nat.size_eq_bits_len]

theorem encodeNat_linear (n : Nat) : (encodeNat n).length ≤ 2*n+1 := by
  have hp : n < 2^n := by
    induction n with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hsize := Nat.size_le.mpr hp
  rw [encodeNat_length]
  omega

theorem encodeList_cons_length {A : Type} (e : A → List Bool) (a : A) (s : List A) :
    (encodeList e (a::s)).length = 1+(e a).length+(encodeList e s).length := by
  simp only [encodeList, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
  omega

theorem row_length (s : List Nat) (h : ∀ x ∈ s, x=1 ∨ x=2) :
    (encodeList encodeNat s).length = 1+4*s.length+2*s.count 2 := by
  induction s with
  | nil => decide
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    rw [encodeList_cons_length, hs]
    rcases ha with rfl | rfl
    · have hn : (encodeNat 1).length = 3 := by decide
      simp [hn]
      omega
    · have hn : (encodeNat 2).length = 5 := by decide
      simp [hn]
      omega

theorem matrix_length (v : Nat) (D : List (List Nat))
    (h : ∀ r ∈ D, r.length=v ∧ ∀ x ∈ r, x=1 ∨ x=2) :
    (encodeList (encodeList encodeNat) D).length =
      1+2*D.length+4*D.length*v+2*D.flatten.count 2 := by
  induction D with
  | nil => simp [encodeList]
  | cons r D ih =>
    have ⟨hlen, hr⟩ := h r (by simp)
    have hD := ih (fun s hs => h s (by simp [hs]))
    rw [encodeList_cons_length, row_length r hr, hD, hlen]
    simp only [List.length_cons, List.flatten_cons, List.count_append, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega

def Full (v : Nat) (D : List (List Nat)) : List Bool :=
  encodeNat v ++ encodeList (encodeList encodeNat) D ++ encodeNat v

theorem payload_length (v : Nat) (D : List (List Nat)) (hD : D.length=v)
    (h : ∀ r ∈ D, r.length=v ∧ ∀ x ∈ r, x=1 ∨ x=2) :
    (Full v D).length = 2*(encodeNat v).length+1+2*v+4*v*v+2*D.flatten.count 2 := by
  simp only [Full, List.length_append, matrix_length v D h, hD]
  omega

def Valid (v : Nat) (D : List (List Nat)) : Prop :=
  D.length = v ∧ ∀ r ∈ D, r.length = v ∧ ∀ x ∈ r, x = 1 ∨ x = 2

def allTwo (v : Nat) : List (List Nat) := List.replicate v (List.replicate v 2)

theorem allTwo_valid (v : Nat) : Valid v (allTwo v) := by
  simp [Valid, allTwo]

private theorem repeat_flatten_count (m v : Nat) :
    (List.replicate m (List.replicate v (2 : Nat))).flatten.count 2 = m*v := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.flatten_cons,
      Nat.succ_mul, Nat.add_comm]

/-- Exact maximal payload at each dimension, without an asymptotic estimate. -/
theorem exact_maximum (v : Nat) :
    IsGreatest { l | ∃ D : List (List Nat), Valid v D ∧ (Full v D).length = l }
      (2*(encodeNat v).length+1+2*v+6*v*v) := by
  constructor
  · refine ⟨allTwo v, allTwo_valid v, ?_⟩
    rw [payload_length v _ (allTwo_valid v).1 (allTwo_valid v).2]
    have hh := repeat_flatten_count v v
    change (allTwo v).flatten.count 2 = v*v at hh
    rw [hh]
    ring
  · rintro l ⟨D,hD,rfl⟩
    rw [payload_length v D hD.1 hD.2]
    have hb := flatten_count_le D v hD.1 fun r hr => (hD.2 r hr).1
    nlinarith only [hb]

/-- The exact worst-case ratio is 71/3, attained at three vertices. -/
theorem ratio_bound (v : Nat) (D : List (List Nat)) (hv : 3 ≤ v) (hD : D.length=v)
    (h : ∀ r ∈ D, r.length=v ∧ ∀ x ∈ r, x=1 ∨ x=2) :
    3*(Full v D).length ≤ 71*(v*(v-1)/2) := by
  have hd := flatten_count_le D v hD fun r hr => (h r hr).1
  rw [payload_length v D hD h]
  by_cases hh : v = 3
  · rw [hh] at hd ⊢
    have henc : (encodeNat 3).length = 5 := by decide
    rw [henc]
    omega
  · have hv' : 4 ≤ v := by omega
    have he := encodeNat_linear v
    have hmain : 2*(encodeNat v).length+1+2*v+4*v*v+2*D.flatten.count 2 ≤ 6*v*v+6*v+3 := by
      nlinarith only [he,hd]
    have hbase : 2*(6*v*v+6*v+3) ≤ 21*(v*(v-1)) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv'
      have hk : 4+k-1 = 3+k := by omega
      rw [hk]
      nlinarith only [Nat.zero_le k, Nat.zero_le (k*k)]
    have hdouble := triangle_double v (by omega)
    omega

/-- 24 is sufficient when the uniform coefficient must be integral. -/
theorem bound24 (v : Nat) (D : List (List Nat)) (hv : 3 ≤ v) (hD : D.length=v)
    (h : ∀ r ∈ D, r.length=v ∧ ∀ x ∈ r, x=1 ∨ x=2) :
    (Full v D).length ≤ 24*(v*(v-1)/2) := by
  have hh := ratio_bound v D hv hD h
  omega

/-- The 3×3 all-two payload attains 71 bits on a 3-bit graph input. -/
theorem witness : (Full 3 (List.replicate 3 (List.replicate 3 2))).length = 71 := by
  decide +kernel

/-- No smaller integer factor works uniformly on the stated class. -/
theorem factor_sharp (c : Nat)
    (h : ∀ (v : Nat) (D : List (List Nat)), 3 ≤ v → D.length=v →
      (∀ r ∈ D, r.length=v ∧ ∀ x ∈ r, x=1 ∨ x=2) →
      (Full v D).length ≤ c*(v*(v-1)/2)) : 24 ≤ c := by
  have hw := h 3 (List.replicate 3 (List.replicate 3 2)) (by decide) (by decide)
    (by simp)
  rw [witness] at hw
  omega

end KarpLength

#print axioms KarpLength.encodeNat_length
#print axioms KarpLength.encodeNat_linear
#print axioms KarpLength.row_length
#print axioms KarpLength.matrix_length
#print axioms KarpLength.payload_length
#print axioms KarpLength.bound24
#print axioms KarpLength.witness
#print axioms KarpLength.factor_sharp
#print axioms KarpLength.exact_maximum
#print axioms KarpLength.ratio_bound
