import Rank

open Nat.Partrec.Code
open EvalnTest

namespace EvalnRegression

def bits (n r : ℕ) : Fin n → Bool := fun i => r.testBit i.val

def runCase (k j : ℕ) : Bool :=
  evaln k .zero j == (if j < k then some 0 else none) &&
  evaln k .id j == (if j < k then some j else none)

def runSize (n : ℕ) : Bool :=
  (List.range (2 ^ n)).all fun r =>
    let w := bits n r
    let i := rank w
    i == r && (List.range (2 * 2 ^ n + 1)).all fun k =>
      runCase k i && runCase k (2 * i) && runCase k 0


#eval show IO Unit from do
  let mut comparisons := 0
  for n in List.range 9 do
    unless runSize n do throw (IO.userError s!"failed for n = {n}")
    comparisons := comparisons + 6 * 2 ^ n * (2 * 2 ^ n + 1)
  IO.println s!"n = 0..8: {comparisons} successful comparisons"

end EvalnRegression
