import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith


namespace CNFPivotal

variable {n : ℕ}

/-- Complement a single input bit. -/
def flip (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !(x j) else x j

@[simp] theorem flip_self (x : Fin n → Bool) (i : Fin n) : flip x i i = !(x i) := by
  simp [flip]

theorem flip_of_ne (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) : flip x i j = x j :=
  by simp [flip, h]

@[simp] theorem flip_flip (x : Fin n → Bool) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

/-- Every Hamming neighbor of a codeword is outside a distance-two code. -/
theorem flip_not_mem {S : Finset (Fin n → Bool)}
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      2 ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card)
    {x : Fin n → Bool} (hx : x ∈ S) (i : Fin n) : flip x i ∉ S := by
  intro hy
  have hne : x ≠ flip x i := by
    intro h
    exact Bool.not_ne_self (x i) ((flip_self x i).symm.trans (congrFun h.symm i))
  have hdiff : Finset.univ.filter (fun j : Fin n => x j ≠ flip x i j) = {i} := by
    ext j
    by_cases h : j = i <;> simp [flip, h]
  have hd := hdist x hx _ hy hne
  rw [hdiff, Finset.card_singleton] at hd
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) hd

/-- Falsifiable clauses cannot contain both polarities of any variable. -/
theorem injOn_of_false {B : Finset (Fin n × Bool)} {y : Fin n → Bool}
    (h : ∀ l ∈ B, y l.1 ≠ l.2) : Set.InjOn Prod.fst (B : Set (Fin n × Bool)) := by
  intro a ha b hb hab
  refine Prod.ext hab ?_
  rw [Bool.eq_not_of_ne (h a ha).symm, Bool.eq_not_of_ne (h b hb).symm, hab]

/-- In particular no falsifiable clause is wider than the input. -/
theorem card_le_of_false {B : Finset (Fin n × Bool)} {y : Fin n → Bool}
    (h : ∀ l ∈ B, y l.1 ≠ l.2) : B.card ≤ n := by
  rw [← Finset.card_image_iff.mpr (injOn_of_false h)]
  simpa using Finset.card_le_univ (B.image Prod.fst)

/-- In any accepting gate every coordinate has a critical clause. The clause is
falsified by flipping that coordinate, so its unique true literal has that coordinate. -/
theorem pivotal {S : Finset (Fin n → Bool)}
    {C : Finset (Finset (Finset (Fin n × Bool)))}
    {x : Fin n → Bool} {A : Finset (Finset (Fin n × Bool))}
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      2 ≤ (Finset.univ.filter (fun j : Fin n => u j ≠ v j)).card)
    (hexact : ∀ u : Fin n → Bool, (∃ G ∈ C, ∀ B ∈ G, ∃ l ∈ B, u l.1 = l.2) ↔ u ∈ S)
    (hA : A ∈ C) (hxA : ∀ B ∈ A, ∃ l ∈ B, x l.1 = l.2) (i : Fin n) :
    ∃ B ∈ A, (i, x i) ∈ B ∧ (∀ l ∈ B, x l.1 = l.2 ↔ l.1 = i) ∧
      Set.InjOn Prod.fst (B : Set (Fin n × Bool)) ∧ (∀ l ∈ B, flip x i l.1 ≠ l.2) := by
  have hx := (hexact x).mp ⟨A, hA, hxA⟩
  have hfail : ¬ ∀ B ∈ A, ∃ l ∈ B, flip x i l.1 = l.2 :=
    fun h => flip_not_mem hdist hx i ((hexact _).mp ⟨A, hA, h⟩)
  obtain ⟨B, hB⟩ := not_forall.mp hfail
  obtain ⟨hBA, hBfalse⟩ := Classical.not_imp.mp hB
  have hf : ∀ l ∈ B, flip x i l.1 ≠ l.2 :=
    fun l hl he => hBfalse ⟨l, hl, he⟩
  have hc : ∀ l ∈ B, x l.1 = l.2 ↔ l.1 = i := by
    intro l hl
    constructor
    · intro he
      by_contra hn
      exact hf l hl ((flip_of_ne x hn).trans he)
    · intro he
      by_contra hn
      apply hf l hl
      simpa only [flip, he, ↓reduceIte] using Bool.not_eq_iff.mpr hn
  obtain ⟨l, hl, he⟩ := hxA B hBA
  have hi := (hc l hl).mp he
  have hlit : l = (i, x i) := Prod.ext hi (he.symm.trans (congrArg x hi))
  exact ⟨B, hBA, hlit ▸ hl, hc, injOn_of_false hf, hf⟩

/-- Reading the critical variable last makes its value forced by the prior bits. -/
theorem forced_of_last {B : Finset (Fin n × Bool)} {x : Fin n → Bool}
    {i : Fin n} {σ : Equiv.Perm (Fin n)}
    (hchar : ∀ l ∈ B, x l.1 = l.2 ↔ l.1 = i)
    (hlast : ∀ j ∈ B.image Prod.fst, j ≠ i → σ j < σ i) :
    ∀ l ∈ B, l = (i, x i) ∨ (σ l.1 < σ i ∧ x l.1 ≠ l.2) := by
  intro l hl
  by_cases hi : l.1 = i
  · exact Or.inl (Prod.ext hi (((hchar l hl).mpr hi).symm.trans (congrArg x hi)))
  · exact Or.inr ⟨hlast _ (Finset.mem_image_of_mem _ hl) hi, mt (hchar l hl).mp hi⟩

end CNFPivotal


namespace CNFCapacity

/-- Even a selected subfamily of critical pairs for a clause has the width bound.
A falsifying assignment after a flip forces all literal signs to be consistent.
The flipped index and the bits outside the clause then determine the whole pair. -/
theorem card_le {n : ℕ} (B : Finset (Fin n × Bool))
    (T : Finset ((Fin n → Bool) × Fin n))
    (h : ∀ p ∈ T, (∃ l ∈ B, p.1 l.1 = l.2) ∧ ∀ l ∈ B,
      (if l.1 = p.2 then !(p.1 l.1) else p.1 l.1) ≠ l.2) :
    T.card ≤ if B.card ≤ n then B.card * 2 ^ (n - B.card) else 0 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact Nat.zero_le _
  let U := B.image Prod.fst
  have hU : U.card = B.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    apply Prod.ext hab
    have ea := Bool.eq_not_of_ne ((h w hw).2 a ha)
    have eb := Bool.eq_not_of_ne ((h w hw).2 b hb)
    change a.1 = b.1 at hab
    rw [hab] at ea
    exact Bool.not_inj (ea.symm.trans eb)
  have hsize : B.card ≤ n := by
    simpa only [hU, Fintype.card_fin] using U.card_le_univ
  simp only [hsize, ↓reduceIte]
  let enc : ((Fin n → Bool) × Fin n) → Fin n × (↥(Uᶜ) → Bool) :=
    fun p => (p.2, fun j => p.1 j)
  calc
    T.card ≤ (U ×ˢ (Finset.univ : Finset (↥(Uᶜ) → Bool))).card := by
      apply Finset.card_le_card_of_injOn enc
      · intro p hp
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        obtain ⟨l, hl, he⟩ := (h p hp).1
        refine Finset.mem_image.mpr ⟨l, hl, ?_⟩
        change l.1 = p.2
        by_contra hne
        exact (h p hp).2 l hl (by simpa only [hne, ↓reduceIte] using he)
      · intro p hp q hq he
        have hi : p.2 = q.2 := congrArg Prod.fst he
        apply Prod.ext _ hi
        funext j
        by_cases hj : j ∈ U
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
          have ep := Bool.eq_not_of_ne ((h p hp).2 l hl)
          have eq := Bool.eq_not_of_ne ((h q hq).2 l hl)
          rw [hi] at ep
          have e := ep.trans eq.symm
          by_cases heq : l.1 = q.2
          · simp only [heq, ↓reduceIte] at e
            simpa only [heq] using Bool.not_inj e
          · simpa only [heq, ↓reduceIte] using e
        · exact congrFun (congrArg Prod.snd he) ⟨j, Finset.mem_compl.mpr hj⟩
    _ = B.card * 2 ^ (n - B.card) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hU]

end CNFCapacity

namespace CNFCapacity

variable {n : ℕ}

/-- All edges leaving the satisfying side of a clause, oriented by the satisfying endpoint. -/
def criticalPairs (B : Finset (Fin n × Bool)) : Finset ((Fin n → Bool) × Fin n) :=
  Finset.univ.filter fun p => (∃ l ∈ B, p.1 l.1 = l.2) ∧ ∀ l ∈ B,
      (if l.1 = p.2 then !(p.1 l.1) else p.1 l.1) ≠ l.2

/-- The upper bound is attained for every clause with no contradictory signs.
Equality does not require any restriction on the clause width beyond consistency. -/
theorem criticalPairs_card (B : Finset (Fin n × Bool)) :
    (criticalPairs B).card =
      if (B.image Prod.fst).card = B.card then B.card * 2 ^ (n - B.card) else 0 := by
  let U := B.image Prod.fst
  by_cases hU : U.card = B.card
  · have hinj : Set.InjOn Prod.fst (B : Set (Fin n × Bool)) := Finset.card_image_iff.mp hU
    have hsize : B.card ≤ n := by simpa only [hU, Fintype.card_fin] using U.card_le_univ
    change (criticalPairs B).card = if U.card = B.card then _ else _
    simp only [hU, ↓reduceIte]
    apply Nat.le_antisymm
    · have h := card_le B (criticalPairs B) (fun _ hp => (Finset.mem_filter.mp hp).2)
      simpa only [hsize, ↓reduceIte] using h
    let sign (i : Fin n) := decide ((i, true) ∈ B)
    have hsign : ∀ l ∈ B, sign l.1 = l.2 := by
      rintro ⟨j, b⟩ hj
      cases b
      · have hne : (j, true) ∉ B := by
          intro ha
          have he : (j, true) = (j, false) := hinj ha hj rfl
          cases he
        simp [sign, hne]
      · simp [sign, hj]
    let point (t : Fin n × (↥(Uᶜ) → Bool)) (j : Fin n) :=
      if hj : j ∈ Uᶜ then t.2 ⟨j, hj⟩ else if j = t.1 then sign j else !(sign j)
    calc
      _ = (U ×ˢ (Finset.univ : Finset (↥(Uᶜ) → Bool))).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hU]
      _ ≤ (criticalPairs B).card := by
        apply Finset.card_le_card_of_injOn (fun t => (point t, t.1))
        · intro t ht
          have htU : t.1 ∈ U := (Finset.mem_product.mp ht).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · obtain ⟨l, hl, e⟩ := Finset.mem_image.mp htU
            refine ⟨l, hl, ?_⟩
            change l.1 = t.1 at e
            rw [← hsign l hl]
            simp [point, e, htU]
          · intro l hl
            have hj : l.1 ∈ U := Finset.mem_image_of_mem _ hl
            rw [← hsign l hl]
            by_cases h : l.1 = t.1 <;> simp [point, hj, h, htU]
        · intro p _ q _ he
          refine Prod.ext (congrArg Prod.snd he) ?_
          funext j
          have hj := congrFun (congrArg Prod.fst he) j.val
          simpa only [point, j.property, ↓reduceDIte] using hj
  · change (criticalPairs B).card = if U.card = B.card then _ else _
    simp only [hU, ↓reduceIte]
    apply Finset.card_eq_zero.mpr
    rcases (criticalPairs B).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact he
    exfalso
    have hf := (Finset.mem_filter.mp hw).2.2
    apply hU
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    apply Prod.ext hab
    have ea := Bool.eq_not_of_ne (hf a ha)
    have eb := Bool.eq_not_of_ne (hf b hb)
    change a.1 = b.1 at hab
    rw [hab] at ea
    exact Bool.not_inj (ea.symm.trans eb)

end CNFCapacity


namespace CNFOrder

open Finset

variable {n : ℕ}

/-- The coordinate read last in a set of positions for the order ranked by σ. -/
abbrev Last (K : Finset (Fin n)) (i : Fin n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ j ∈ K, j ≠ i → σ j < σ i

/-- Every order has exactly one last coordinate on a nonempty support. -/
theorem sum_last_one (K : Finset (Fin n)) (hK : K.Nonempty) (σ : Equiv.Perm (Fin n)) :
    (∑ i ∈ K, if Last K i σ then 1 else 0) = (1 : ℕ) := by
  obtain ⟨i, hi, hmax⟩ := K.exists_max_image σ hK
  rw [sum_eq_single_of_mem i hi]
  · have h : Last K i σ := fun j hj hji => (hmax j hj).lt_of_ne (σ.injective.ne hji)
    exact ite_eq_left_iff.mpr fun hn => (hn h).elim
  · intro j hj hji
    have h : ¬ Last K j σ := fun h => (hmax j hj).not_gt (h i hi hji.symm)
    exact ite_eq_right_iff.mpr fun hp => (h hp).elim

private theorem last_swap {K : Finset (Fin n)} {i j : Fin n} (hj : j ∈ K)
    {σ : Equiv.Perm (Fin n)} (hi : Last K i σ) :
    Last K j ((Equiv.swap i j).trans σ) := by
  intro x hx hxj
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_right]
  by_cases hxi : x = i
  · subst x
    rw [Equiv.swap_apply_left]
    exact hi j hj hxj.symm
  · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    exact hi x hx hxi

/-- Precomposing by the transposition of two coordinates gives a bijection of their fibers. -/
theorem card_last_eq {K : Finset (Fin n)} {i j : Fin n} (hi : i ∈ K) (hj : j ∈ K) :
    (univ.filter (Last K i)).card = (univ.filter (Last K j)).card := by
  refine card_bij' (fun σ _ => (Equiv.swap i j).trans σ)
    (fun σ _ => (Equiv.swap i j).trans σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, last_swap hj (mem_filter.mp hσ).2⟩
  · intro σ hσ
    rw [Equiv.swap_comm]
    exact mem_filter.mpr ⟨mem_univ _, last_swap hi (mem_filter.mp hσ).2⟩
  · intro σ _
    exact Equiv.ext fun x => congrArg σ (Equiv.swap_apply_self i j x)
  · intro σ _
    exact Equiv.ext fun x => congrArg σ (Equiv.swap_apply_self i j x)

/-- Exact last-coordinate count, without division or rounding. -/
theorem card_last (K : Finset (Fin n)) (i : Fin n) (hi : i ∈ K) :
    K.card * (univ.filter (Last K i)).card = Fintype.card (Equiv.Perm (Fin n)) := by
  calc
    _ = ∑ _j ∈ K, (univ.filter (Last K i)).card := by rw [sum_const, Nat.nsmul_eq_mul]
    _ = ∑ j ∈ K, (univ.filter (Last K j)).card :=
      sum_congr rfl fun _ hj => card_last_eq hi hj
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ K, if Last K j σ then 1 else 0 := by
      simp only [card_filter]
      rw [sum_comm]
    _ = _ := by simp only [sum_last_one K ⟨i, hi⟩, sum_const, Nat.nsmul_eq_mul,
      Nat.mul_one, card_univ]

theorem sum_last (K : Finset (Fin n)) (i : Fin n) (hi : i ∈ K) :
    K.card * (∑ σ : Equiv.Perm (Fin n), if Last K i σ then 1 else 0) =
      Fintype.card (Equiv.Perm (Fin n)) := by
  rw [← card_filter]
  exact card_last K i hi

end CNFOrder


namespace CNFKraft

variable {n : ℕ}

/-- Write the free guesses on `T`, leaving all other bits unchanged. -/
private def fill (x : Fin n → Bool) (T : Finset (Fin n)) (u : T → Bool) (i : Fin n) : Bool :=
  if h : i ∈ T then u ⟨i, h⟩ else x i

private def cube (x : Fin n → Bool) (T : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.image (fill x T)

private theorem cube_card (x : Fin n → Bool) (T : Finset (Fin n)) :
    (cube x T).card = 2 ^ T.card := by
  have hinj : Function.Injective (fill x T) := by
    intro u v h
    funext i
    simpa [fill, i.property] using congrFun h i.val
  rw [cube, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private theorem cube_agree {x z : Fin n → Bool} {T : Finset (Fin n)}
    (hz : z ∈ cube x T) {i : Fin n} (hi : i ∉ T) : z i = x i := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
  simp [fill, hi]

/-- At a first differing bit, neither assignment can have a forcing clause:
the other assignment would falsify every literal in it. -/
private theorem not_forced (σ : Equiv.Perm (Fin n)) {x y : Fin n → Bool}
    {i : Fin n} (hdiff : x i ≠ y i) (hearly : ∀ j, σ j < σ i → x j = y j)
    {A : Finset (Finset (Fin n × Bool))} (hy : ∀ B ∈ A, ∃ l ∈ B, y l.1 = l.2)
    (hf : ∃ B ∈ A, ∀ l ∈ B, l = (i, x i) ∨ (σ l.1 < σ i ∧ x l.1 ≠ l.2)) :
    False := by
  obtain ⟨B, hB, hforce⟩ := hf
  obtain ⟨l, hl, htrue⟩ := hy B hB
  rcases hforce l hl with rfl | ⟨hlt, hfalse⟩
  · exact hdiff htrue.symm
  · exact hfalse ((hearly l.1 hlt).trans htrue)

/-- The guess subcubes of distinct satisfying assignments of a single CNF
are disjoint, so the sum of their volumes is at most the full cube's volume. -/
theorem kraft (σ : Equiv.Perm (Fin n)) (A : Finset (Finset (Fin n × Bool)))
    (X : Finset (Fin n → Bool)) (F : (Fin n → Bool) → Finset (Fin n))
    (hsat : ∀ x ∈ X, ∀ B ∈ A, ∃ l ∈ B, x l.1 = l.2)
    (hforced : ∀ x ∈ X, ∀ i ∈ F x, ∃ B ∈ A, ∀ l ∈ B,
      l = (i, x i) ∨ (σ l.1 < σ i ∧ x l.1 ≠ l.2)) :
    (∑ x ∈ X, (2 : ℕ) ^ (F x).card) ≤ 2 ^ n := by
  have hdisj : (X : Set (Fin n → Bool)).PairwiseDisjoint (fun x => cube x (F x)) := by
    intro x hx y hy hxy
    let D := Finset.univ.filter (fun j : Fin n => x j ≠ y j)
    have hD : D.Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨i, hi, hmin⟩ := D.exists_min_image σ hD
    have hdiff := (Finset.mem_filter.mp hi).2
    have hearly : ∀ j, σ j < σ i → x j = y j := by
      intro j hj
      by_contra hne
      exact (not_le_of_gt hj) (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hix : i ∉ F x := fun h =>
      not_forced σ hdiff hearly (hsat y hy) (hforced x hx i h)
    have hiy : i ∉ F y := fun h =>
      not_forced σ hdiff.symm (fun j hj => (hearly j hj).symm) (hsat x hx) (hforced y hy i h)
    refine Finset.disjoint_left.mpr ?_
    intro z hzx hzy
    exact hdiff ((cube_agree hzx hix).symm.trans (cube_agree hzy hiy))
  have hcard := Finset.card_le_univ (X.biUnion fun x => cube x (F x))
  rw [Finset.card_biUnion hdisj, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  simpa only [cube_card] using hcard

end CNFKraft


namespace CNFArithmetic

lemma succ_le_pow (s : ℕ) : s + 1 ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    omega

theorem integerSupport (F D : ℕ) :
    (F + 1) * 2 ^ D ≤ 2 ^ F + D * 2 ^ D := by
  by_cases h : D ≤ F
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    have hh := Nat.mul_le_mul_left (2 ^ D) (succ_le_pow s)
    nlinarith only [hh]
  · have hh : F + 1 ≤ D := by omega
    exact (Nat.mul_le_mul_right _ hh).trans (Nat.le_add_left _ _)

theorem singleWeight (n k m : ℕ) (h : k < m) :
    (if m ≤ n then (m-k) * 2^(n-m) else 0) ≤ 2^(n-(k+1)) := by
  split_ifs with hmn
  · have hdiff : m-k = (m-(k+1))+1 := by omega
    have hexp : n-(k+1) = (m-(k+1))+(n-m) := by omega
    rw [hdiff, hexp, pow_add]
    exact Nat.mul_le_mul_right _ (succ_le_pow _)
  · exact Nat.zero_le _

theorem weightBound {α : Type*} (W : Finset α) (width : α → ℕ) (n k : ℕ)
    (hW : ∀ B ∈ W, k < width B) :
    (∑ B ∈ W, if width B ≤ n then (width B-k) * 2^(n-width B) else 0) ≤
      W.card * 2^(n-(k+1)) := by
  calc
    _ ≤ ∑ _B ∈ W, (2^(n-(k+1)) : ℕ) :=
      Finset.sum_le_sum fun B hB => singleWeight n k (width B) (hW B hB)
    _ = _ := by simp

end CNFArithmetic

namespace CNFArithmetic
open Finset

theorem arithmeticFinish {P X : Type*} (orders : Finset P) (words : Finset X)
    (F : P → X → ℕ) (n k gates w : ℕ) (hne : orders.Nonempty)
    (hcap : ∀ p ∈ orders, (∑ x ∈ words, 2 ^ F p x) ≤ gates * 2^n)
    (hforce : orders.card * (words.card * n) ≤
      k * (∑ p ∈ orders, ∑ x ∈ words, F p x) + orders.card * w)
    (D : ℕ) :
    words.card * (n+k) * 2^D ≤ k * gates * 2^n + (words.card*k*D+w)*2^D := by
  let A := ∑ p ∈ orders, ∑ x ∈ words, F p x
  let B := ∑ p ∈ orders, ∑ x ∈ words, 2 ^ F p x
  change orders.card * (words.card * n) ≤ k * A + orders.card * w at hforce
  have hs : (A + orders.card * words.card) * 2^D ≤
      B + orders.card * words.card * D * 2^D := by
    have h := sum_le_sum (s := orders) fun p _ =>
      sum_le_sum (s := words) fun x _ => integerSupport (F p x) D
    simpa [A, B, add_mul, sum_add_distrib, ← sum_mul, mul_assoc] using h
  have hb : B ≤ orders.card * (gates * 2^n) := by
    simpa [B] using (sum_le_sum (s := orders) hcap)
  have hm := Nat.mul_le_mul_left k hs
  have hf := Nat.mul_le_mul_right (2^D) hforce
  have hc := Nat.mul_le_mul_left k hb
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hne)
  -- Scale the two inequalities and cancel the shared forced-count term.
  nlinarith only [hm, hf, hc]

end CNFArithmetic

namespace CNFArithmetic
open Finset

/-- Double count the charge to wider-than-allowed clauses, without division. -/
theorem lossBudget {T B : Type*} [DecidableEq B] (pairs : Finset T) (clauses : Finset B)
    (chosen : T → B) (m : B → ℕ) (L : T → ℕ) (n k q : ℕ)
    (hchosen : ∀ t ∈ pairs, chosen t ∈ clauses)
    (hm : ∀ t ∈ pairs, m (chosen t) * L t = q)
    (hcard : ∀ b ∈ clauses, (pairs.filter (fun t => chosen t = b)).card ≤
      if m b ≤ n then m b * 2^(n-m b) else 0) :
    q * pairs.card ≤ k * (∑ t ∈ pairs, L t) +
      q * (∑ b ∈ clauses.filter (fun b => k < m b),
        if m b ≤ n then (m b-k)*2^(n-m b) else 0) := by
  classical
  let f := fun t => (m (chosen t)-k) * L t
  have hmain : q * pairs.card ≤ k * (∑ t ∈ pairs, L t) + ∑ t ∈ pairs, f t := by
    have H := sum_le_sum (s := pairs) fun t ht => show q ≤ k * L t + f t by
      rw [← hm t ht, ← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    simpa [sum_add_distrib, mul_sum, Nat.mul_comm _ q] using H
  apply hmain.trans
  apply Nat.add_le_add_left
  rw [← sum_fiberwise_of_maps_to hchosen f]
  rw [mul_sum, sum_filter]
  apply sum_le_sum
  intro b hb
  let R := pairs.filter (fun t => chosen t = b)
  have hL : (∑ t ∈ R, L t) * m b = R.card * q := by
    rw [sum_mul]
    calc
      _ = ∑ _t ∈ R, q := by
        apply sum_congr rfl
        intro t ht
        obtain ⟨ht, he⟩ := mem_filter.mp ht
        rw [Nat.mul_comm, ← he, hm t ht]
      _ = _ := by simp
  have hfactor : (∑ t ∈ R, f t) = (m b-k) * ∑ t ∈ R, L t := by
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    have he := (mem_filter.mp ht).2
    simp [f, he]
  change (∑ t ∈ R, f t) ≤ _
  rw [hfactor]
  by_cases hk : k < m b
  · simp only [hk, ite_true]
    have hpos : 0 < m b := by omega
    by_cases hn : m b ≤ n
    · simp only [hn, ite_true]
      have hc : R.card ≤ m b * 2^(n-m b) := by simpa [R, hn] using hcard b hb
      have hsum : (∑ t ∈ R, L t) ≤ q * 2^(n-m b) := by
        apply Nat.le_of_mul_le_mul_left _ hpos
        rw [Nat.mul_comm (m b) (∑ t ∈ R, L t), hL]
        exact (Nat.mul_le_mul_right q hc).trans (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using (Nat.le_refl _))
      exact (Nat.mul_le_mul_left _ hsum).trans (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using (Nat.le_refl _))
    · simp only [hn, ite_false, mul_zero]
      have hc : R.card = 0 := by
        have := hcard b hb
        simp only [R, hn, ite_false] at *
        omega
      simp [card_eq_zero.mp hc]
  · simp [hk, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hk)]

end CNFArithmetic


namespace CNFCounting
open Finset

theorem exact
    (n k : ℕ) (S : Finset (Fin n → Bool)) (C : Finset (Finset (Finset (Fin n × Bool))))
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      2 ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card)
    (hexact : ∀ x : Fin n → Bool,
      (∃ A ∈ C, ∀ B ∈ A, ∃ l ∈ B, x l.1 = l.2) ↔ x ∈ S) :
    let W := (C.biUnion id).filter (fun B => k < B.card)
    let w := ∑ B ∈ W, if B.card ≤ n then (B.card - k) * 2^(n-B.card) else 0
    (∀ D : ℕ, S.card * (n+k) * 2^D ≤ k * C.card * 2^n + (S.card*k*D+w) * 2^D) ∧
    w ≤ W.card * 2^(n-(k+1)) := by
  classical
  let W := (C.biUnion id).filter (fun B => k < B.card)
  let w := ∑ B ∈ W, if B.card ≤ n then (B.card-k)*2^(n-B.card) else 0
  change (∀ D : ℕ, S.card * (n+k) * 2^D ≤ k * C.card * 2^n +
    (S.card*k*D+w)*2^D) ∧ w ≤ W.card * 2^(n-(k+1))
  refine ⟨?_, CNFArithmetic.weightBound W card n k (fun B h => (mem_filter.mp h).2)⟩
  let gate (x : Fin n → Bool) : Finset (Finset (Fin n × Bool)) :=
    if hx : x ∈ S then Classical.choose ((hexact x).mpr hx) else ∅
  have gate_spec (x : Fin n → Bool) (hx : x ∈ S) :
      gate x ∈ C ∧ ∀ B ∈ gate x, ∃ l ∈ B, x l.1 = l.2 := by
    simpa [gate, hx] using Classical.choose_spec ((hexact x).mpr hx)
  let pivotal := fun x (hx : x ∈ S) i =>
    CNFPivotal.pivotal hdist hexact (gate_spec x hx).1 (gate_spec x hx).2 i
  let clause (x : Fin n → Bool) (i : Fin n) : Finset (Fin n × Bool) :=
    if hx : x ∈ S then Classical.choose (pivotal x hx i) else ∅
  have clause_spec (x : Fin n → Bool) (hx : x ∈ S) (i : Fin n) :
      clause x i ∈ gate x ∧ (i, x i) ∈ clause x i ∧
      (∀ l ∈ clause x i, x l.1 = l.2 ↔ l.1 = i) ∧
      Set.InjOn (@Prod.fst (Fin n) Bool) ((clause x i : Finset (Fin n × Bool)) : Set (Fin n × Bool)) ∧
      (∀ l ∈ clause x i, CNFPivotal.flip x i l.1 ≠ l.2) := by
    simpa [clause, hx] using Classical.choose_spec (pivotal x hx i)
  let last (x : Fin n → Bool) (i : Fin n) :=
    CNFOrder.Last ((clause x i).image Prod.fst) i
  let F (p : Equiv.Perm (Fin n)) (x : Fin n → Bool) :=
    Finset.univ.filter (fun i => last x i p)
  let orders : Finset (Equiv.Perm (Fin n)) := Finset.univ
  let pairs : Finset ((Fin n → Bool) × Fin n) := S ×ˢ Finset.univ
  let L (t : (Fin n → Bool) × Fin n) :=
    (orders.filter (last t.1 t.2)).card
  have hcap (p : Equiv.Perm (Fin n)) (_hp : p ∈ orders) :
      (∑ x ∈ S, 2 ^ (F p x).card) ≤ C.card * 2^n := by
    rw [← sum_fiberwise_of_maps_to (g := gate) (fun x hx => (gate_spec x hx).1)]
    calc
      _ ≤ ∑ _A ∈ C, (2^n : ℕ) := by
        apply sum_le_sum
        intro A _hA
        apply CNFKraft.kraft p A (S.filter (fun x => gate x = A)) (F p)
        · intro x hx
          obtain ⟨hx, hgate⟩ := mem_filter.mp hx
          rw [← hgate]
          exact (gate_spec x hx).2
        · intro x hx i hi
          obtain ⟨hx, hgate⟩ := mem_filter.mp hx
          obtain ⟨hB, hiB, hs, hinj, _⟩ := clause_spec x hx i
          refine ⟨clause x i, hgate ▸ hB, ?_⟩
          intro l hl
          by_cases hli : l.1 = i
          · exact Or.inl (hinj hl hiB hli)
          · exact Or.inr ⟨(mem_filter.mp hi).2 l.1
                (mem_image_of_mem Prod.fst hl) hli, fun h => hli ((hs l hl).1 h)⟩
      _ = _ := by simp
  have hchosen (t : (Fin n → Bool) × Fin n) (ht : t ∈ pairs) :
      clause t.1 t.2 ∈ C.biUnion id := by
    have hx := (mem_product.mp ht).1
    exact mem_biUnion.mpr ⟨gate t.1, (gate_spec t.1 hx).1, (clause_spec t.1 hx t.2).1⟩
  have hm (t : (Fin n → Bool) × Fin n) (ht : t ∈ pairs) :
      (clause t.1 t.2).card * L t = orders.card := by
    obtain ⟨_, hi, _, hinj, _⟩ := clause_spec t.1 (mem_product.mp ht).1 t.2
    have hinjCard : ((clause t.1 t.2).image Prod.fst).card =
        (clause t.1 t.2).card := card_image_of_injOn hinj
    rw [← hinjCard]
    exact CNFOrder.card_last _ _ (mem_image_of_mem Prod.fst hi)
  have hcard (B : Finset (Fin n × Bool)) (_hB : B ∈ C.biUnion id) :
      (pairs.filter (fun t => clause t.1 t.2 = B)).card ≤
        if B.card ≤ n then B.card * 2^(n-B.card) else 0 := by
    apply CNFCapacity.card_le
    intro t ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    obtain ⟨_, hi, _, _, hf⟩ := clause_spec t.1 (mem_product.mp ht).1 t.2
    exact ⟨⟨(t.2,t.1 t.2), he ▸ hi, rfl⟩, he ▸ hf⟩
  have hsum : (∑ t ∈ pairs, L t) = ∑ p ∈ orders, ∑ x ∈ S, (F p x).card := by
    simp only [pairs, sum_product, L, F, card_filter]
    calc
      _ = ∑ x ∈ S, ∑ p ∈ orders, ∑ i : Fin n, if last x i p then 1 else 0 := by
        apply sum_congr rfl
        intro x _hx
        exact sum_comm
      _ = _ := sum_comm
  have hforce := CNFArithmetic.lossBudget pairs (C.biUnion id)
    (fun t => clause t.1 t.2) card L n k orders.card hchosen hm hcard
  rw [hsum] at hforce
  simp only [pairs, card_product, card_univ, Fintype.card_fin] at hforce
  intro D
  exact CNFArithmetic.arithmeticFinish orders S (fun p x => (F p x).card) n k C.card w
    ⟨Equiv.refl _, mem_univ _⟩ hcap hforce D

end CNFCounting
