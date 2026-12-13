import SliceLaw
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
open scoped BigOperators
namespace OrbitAction

def cornerCode {n : Nat} (v : Vertex n) : Nat :=
  ∑ i : Fin n, if v i then 2 ^ i.val else 0

def fromMask {n : Nat} (m : Nat) : Table n := fun v => m.testBit (cornerCode v)

def mask5 (i : Fin 5) : Nat := ![1, 7, 0x2a00a8, 0x51454551, 0xbed7d7be] i
def mask6 (i : Fin 5) : Nat := ![1, 7, 0xe700000000, 0x1551544554451551, 0x6ff6f99ff99f6ff6] i
def ticket5 (i : Fin 5) : Nat := ![2256, 2820, 1780, 1005, 570] i
def ticket6 (i : Fin 5) : Nat := ![68976, 61968, 160544, 42684, 13451] i

def profile {n : Nat} (mask tickets : Fin 5 → Nat) (q : Query n) : Nat :=
  ∑ i : Fin 5, tickets i * response (fromMask (mask i)) q

theorem ticket5_sum : (∑ i, ticket5 i) = 8431 := by decide +kernel
theorem ticket6_sum : (∑ i, ticket6 i) = 347623 := by decide +kernel

set_option maxHeartbeats 0 in
theorem mask5_nonzero : ∀ i : Fin 5, ∃ v : Vertex 5, fromMask (mask5 i) v = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem mask6_nonzero : ∀ i : Fin 5, ∃ v : Vertex 6, fromMask (mask6 i) v = true := by decide +kernel

end OrbitAction
