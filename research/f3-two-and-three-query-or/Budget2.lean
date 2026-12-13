import Certificate

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0
open scoped BigOperators
namespace SmallBatch
open RandomOR3 (Table Query)
namespace Budget2

abbrev P := Fin 21
abbrev W := Fin 25

def tickets : P → List Query × Nat := ![([2,17],8),
  ([5,17],6),
  ([5,20],7),
  ([6,25],1),
  ([7,24],1),
  ([8,14],13),
  ([8,16],1),
  ([8,20],5),
  ([11,23],8),
  ([15,25],1),
  ([17,20],5),
  ([18,25],6),
  ([18,26],6),
  ([19,24],6),
  ([19,26],6),
  ([20,21],1),
  ([21,26],6),
  ([22,24],1),
  ([22,26],6),
  ([23,24],5),
  ([23,25],5)]
def worlds : W → Table × Nat := ![(1,4),
  (2,6),
  (4,6),
  (7,4),
  (8,4),
  (13,4),
  (16,6),
  (19,4),
  (23,2),
  (32,4),
  (35,4),
  (42,4),
  (64,4),
  (81,4),
  (84,4),
  (128,6),
  (138,4),
  (142,2),
  (176,4),
  (178,2),
  (189,8),
  (196,4),
  (200,4),
  (212,2),
  (224,4)]
def ptotal (f : Table) : Nat := ∑ p, (tickets p).2 * hit f (tickets p).1
def total (qs : List Query) : Nat := ∑ w, (worlds w).2 * hit (worlds w).1 qs

theorem coverage_check : ∀ f : Table, f ≠ 0 → 84 ≤ ptotal f := by decide +kernel

theorem pair_check : ∀ a b : Query, total [a,b] ≤ 84 := by decide +kernel

theorem complete_check (qs : List Query) (h : qs.length ≤ 2) : total qs ≤ 84 := by
  rcases qs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
  · simp [total, hit, bit]
  · simpa [total, hit] using pair_check a a
  · exact pair_check a b
  · simp at h

def cert : Certificate P W 2 104 84 where
  lists p := (tickets p).1
  tickets p := (tickets p).2
  worlds w := (worlds w).1
  adversary w := (worlds w).2
  positive_denominator := by decide
  cap_le := by decide
  lists_length := by decide +kernel
  ticket_total := by decide +kernel
  adversary_total := by decide +kernel
  nonzero := by decide +kernel
  primal := coverage_check
  dual := complete_check

end Budget2
end SmallBatch
