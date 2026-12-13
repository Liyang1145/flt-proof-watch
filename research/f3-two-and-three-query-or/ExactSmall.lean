import ExactGeneric
import Budget2
import Budget3

set_option autoImplicit false
namespace SmallBatch

theorem two_exact_coverage : IsGreatest {c | FeasibleCoverage 2 c} (21/26 : ℚ) := by
  convert exact_coverage Budget2.cert using 1
  norm_num [value]

theorem two_exact_error : IsLeast {e | FeasibleError 2 e} (5/31 : ℚ) := by
  convert exact_error Budget2.cert using 1
  norm_num [symmetricError, value]

theorem three_exact_coverage : IsGreatest {c | FeasibleCoverage 3 c} (26/27 : ℚ) := by
  convert exact_coverage Budget3.cert using 1
  norm_num [value]

theorem three_exact_error : IsLeast {e | FeasibleError 3 e} (1/28 : ℚ) := by
  convert exact_error Budget3.cert using 1
  norm_num [symmetricError, value]

end SmallBatch

#print axioms RandomOR3.decodeTable_bijective
#print axioms RandomOR3.decodeQuery_bijective
#print axioms SmallBatch.fast_correct
#print axioms SmallBatch.Budget2.coverage_check
#print axioms SmallBatch.Budget2.pair_check
#print axioms SmallBatch.Budget3.coverage_check
#print axioms SmallBatch.Budget3.sorted_triple_check
#print axioms SmallBatch.exact_coverage
#print axioms SmallBatch.exact_error
#print axioms SmallBatch.two_exact_coverage
#print axioms SmallBatch.two_exact_error
#print axioms SmallBatch.three_exact_coverage
#print axioms SmallBatch.three_exact_error
