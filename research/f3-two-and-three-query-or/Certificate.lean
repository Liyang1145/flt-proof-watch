import HitCode

set_option autoImplicit false
open scoped BigOperators
namespace SmallBatch
open RandomOR3 (Table Query eval)
open AdaptiveOR BatchOR

structure Certificate (P W : Type) [Fintype P] [Fintype W] (T D C : Nat) where
  lists : P → List Query
  tickets : P → Nat
  worlds : W → Table
  adversary : W → Nat
  positive_denominator : 0 < D
  cap_le : C ≤ D
  lists_length : ∀ p, (lists p).length ≤ T
  ticket_total : (∑ p, tickets p) = D
  adversary_total : (∑ w, adversary w) = D
  nonzero : ∀ w, worlds w ≠ 0
  primal : ∀ f : Table, f ≠ 0 → C ≤ ∑ p, tickets p * hit f (lists p)
  dual : ∀ qs : List Query, qs.length ≤ T → (∑ w, adversary w * hit (worlds w) qs) ≤ C

variable {P W : Type} [Fintype P] [Fintype W] {T D C : Nat}

def queryMass (a : Certificate P W T D C) (p : P) : ℚ := (a.tickets p : ℚ) / D
def value (_ : Certificate P W T D C) : ℚ := (C : ℚ) / D

theorem value_bounds (a : Certificate P W T D C) : 0 ≤ value a ∧ value a ≤ 1 := by
  have h : (0 : ℚ) < D := by exact_mod_cast a.positive_denominator
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) h.le
  · have hh : (C : ℚ) ≤ D := by exact_mod_cast a.cap_le
    exact (div_le_iff₀ h).2 (by simpa using hh)

theorem query_law (a : Certificate P W T D C) : Law (queryMass a) := by
  have h : (0 : ℚ) < D := by exact_mod_cast a.positive_denominator
  constructor
  · intro p; exact div_nonneg (Nat.cast_nonneg _) h.le
  · unfold queryMass
    simp [← Finset.sum_div, ← Nat.cast_sum, a.ticket_total, h.ne']

theorem primal_guarantee (a : Certificate P W T D C) (f : Table) (hf : f ≠ 0) :
    value a ≤ coverage (queryMass a) a.lists (eval f) := by
  have h : (0 : ℚ) < D := by exact_mod_cast a.positive_denominator
  have hp : (C : ℚ) ≤ (∑ p, a.tickets p * hit f (a.lists p) : Nat) := by
    exact_mod_cast a.primal f hf
  calc
    _ ≤ ((∑ p, a.tickets p * hit f (a.lists p) : Nat) : ℚ) / D :=
      div_le_div_of_nonneg_right hp h.le
    _ = _ := by
      unfold coverage queryMass
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      rw [← hit_cast, Nat.cast_mul]
      ring

theorem no_better_coverage (a : Certificate P W T D C) {S : Type*} [Fintype S] (r : S → ℚ)
    (hr : Law r) (qs : S → List Query) (hT : ∀ s, (qs s).length ≤ T)
    (c : ℚ) (hc : ∀ f : Table, f ≠ 0 → c ≤ coverage r qs (eval f)) :
    c ≤ value a := by
  have hd : (0 : ℚ) < D := by exact_mod_cast a.positive_denominator
  have hsum : (∑ w : W, (a.adversary w : ℚ)) = D := by
    rw [← Nat.cast_sum, a.adversary_total]
  have hcap (l : List Query) (hl : l.length ≤ T) :
      (∑ w, (a.adversary w : ℚ) *
        bitWeight (seen (eval (a.worlds w)) l)) ≤ C := by
    simp only [← hit_cast, ← Nat.cast_mul, ← Nat.cast_sum]
    exact_mod_cast a.dual l hl
  have h1 : (D : ℚ) * c ≤ ∑ w, (a.adversary w : ℚ) * coverage r qs (eval (a.worlds w)) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hc _ (a.nonzero w)) (Nat.cast_nonneg _)
  have hswap :
      (∑ w, (a.adversary w : ℚ) * coverage r qs (eval (a.worlds w))) =
        ∑ s, r s * ∑ w, (a.adversary w : ℚ) *
          bitWeight (seen (eval (a.worlds w)) (qs s)) := by
    simp only [coverage, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro w _
    ring
  have h2 : (∑ s, r s * ∑ w, (a.adversary w : ℚ) *
      bitWeight (seen (eval (a.worlds w)) (qs s))) ≤ C := by
    calc
      _ ≤ ∑ s, r s * (C : ℚ) := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hcap (qs s) (hT s)) (hr.1 s)
      _ = _ := by rw [← Finset.sum_mul, hr.2, one_mul]
  exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using (h1.trans (hswap.le.trans h2)))

def symmetricError (a : Certificate P W T D C) : ℚ :=
  (1-value a)/(2-value a)

theorem lower_error (a : Certificate P W T D C) {S : Type*} [Fintype S] (r : S → ℚ) (hr : Law r)
    (t : S → Tree Query (ZMod 3)) (hT : ∀ s, (zeroPath (t s)).length ≤ T)
    (eps : ℚ) (he : 0 ≤ eps) (he' : eps < 1)
    (hz : approval r t (fun _ => 0) ≤ eps)
    (hp : ∀ f : Table, f ≠ 0 → 1-eps ≤ approval r t (eval f)) : symmetricError a ≤ eps := by
  let pos (f : Query → ZMod 3) : Prop := ∃ x : Table, x ≠ 0 ∧ f = eval x
  have hpos (f : Query → ZMod 3) (h : pos f) : 1-eps ≤ approval r t f := by
    obtain ⟨x,hx, rfl⟩ := h
    exact hp x hx
  obtain ⟨hw, hl, ht⟩ := adaptive_to_batches r hr t T hT eps eps he' he pos hz hpos
  have hc := no_better_coverage a (conditionedMass r t) hw _ hl (1-eps/(1-eps))
    (fun x hx => ht _ ⟨x,hx,rfl⟩)
  have hden : 0 < 1-eps := sub_pos.mpr he'
  have hc' : 1-value a ≤ eps/(1-eps) := by linarith only [hc]
  have hprod := (le_div_iff₀ hden).1 hc'
  have hcap := (value_bounds a).2
  have hden' : 0 < 2-value a := by linarith
  apply (div_le_iff₀ hden').2
  nlinarith only [hprod]

def attaining (a : Certificate P W T D C) : Option P → Tree Query (ZMod 3) := mixBatch a.lists
def attainingMass (a : Certificate P W T D C) : Option P → ℚ := mixMass (symmetricError a) (queryMass a)

theorem attained_error (a : Certificate P W T D C) :
    Law (attainingMass a) ∧
    (∀ f p, runCost f (attaining a p) ≤ T) ∧
    (∀ p, (zeroPath (attaining a p)).length ≤ T) ∧
    approval (attainingMass a) (attaining a) (fun _ => 0) = symmetricError a ∧
    ∀ f : Table, f ≠ 0 →
      1-symmetricError a ≤ approval (attainingMass a) (attaining a) (eval f) := by
  obtain ⟨hp,hp'⟩ := value_bounds a
  obtain ⟨h0,hhalf,hp''⟩ := symmetric_point (value a) hp hp'
  have hlt : symmetricError a < 1 := by
    change symmetricError a ≤ 1/2 at hhalf
    linarith
  let pos (f : Query → ZMod 3) : Prop := ∃ x : Table, x ≠ 0 ∧ f = eval x
  have hpos (f : Query → ZMod 3) (h : pos f) :
      1-symmetricError a/(1-symmetricError a) ≤ coverage (queryMass a) a.lists f := by
    obtain ⟨x,hx,rfl⟩ := h
    change 1-symmetricError a/(1-symmetricError a) = value a at hp''
    rw [hp'']
    exact primal_guarantee a x hx
  obtain ⟨hl,hb,hbz,hz,hc⟩ := batches_to_adaptive (queryMass a) (query_law a) a.lists T
    a.lists_length (symmetricError a) (symmetricError a) h0 hlt pos hpos
  exact ⟨hl,hb,hbz,hz,fun x hx => hc _ ⟨x,hx,rfl⟩⟩

end SmallBatch
