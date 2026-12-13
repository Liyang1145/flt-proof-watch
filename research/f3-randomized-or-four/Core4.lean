import Data4

set_option autoImplicit false
open scoped BigOperators

namespace RandomOR4

def weight : Nat → Nat
  | 1 => 16
  | 2 => 28
  | 3 => 39
  | 4 => 236
  | _ => 0

def pc4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

def pc8 (t : Nat) : Nat := pc4 (t % 16) + pc4 ((t / 16) % 16)

def count3 (f : Half) (q : Q3) : Nat := pc8 (f.val &&& faceMask q)

def detect (c : Nat) : Nat := if c % 3 = 0 then 0 else 1

def pairScore (f g : Half) : Nat :=
  ∑ q : Q3,
    let k := RandomOR3.dim q
    let a := count3 f q
    let b := count3 g q
    weight k * detect a + weight k * detect b + weight (k+1) * detect (a+b)

def ticket (q : Query) : Nat :=
  weight (RandomOR3.dim q.1 + (if q.2 = 2 then 1 else 0))

def hit (f : Table) (q : Query) : Nat :=
  detect (if q.2 = 0 then count3 f.1 q.1 else
    if q.2 = 1 then count3 f.2 q.1 else count3 f.1 q.1 + count3 f.2 q.1)

abbrev Index := Fin 168

def hard (i : Index) : Table × Nat := witnesses.getD i.val ((0,0), 0)

theorem tickets_total : (∑ q : Query, ticket q) = 1732 := by decide +kernel

set_option maxRecDepth 10000 in
theorem witnesses_total : (∑ i : Index, (hard i).2) = 3464 := by decide +kernel

set_option maxRecDepth 10000 in
theorem witnesses_nonzero : ∀ i : Index, (hard i).1 ≠ (0,0) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
theorem point_cap : ∀ a : Q3, ∀ b : Fin 3,
    (∑ i : Index, (hard i).2 * hit (hard i).1 (a,b)) ≤ 1248 := by
  decide +kernel

end RandomOR4
