import AffineShard000
import AffineShard001
import AffineShard002
import AffineShard003
import AffineShard004
import AffineShard005
import AffineShard006
import AffineShard007
import AffineShard008
import AffineShard009
import AffineShard010
import AffineShard011
import AffineShard012
import AffineShard013
import AffineShard014
import AffineShard015
import AffineShard016
import AffineShard017
import AffineShard018
import AffineShard019
import AffineShard020
import AffineShard021
import AffineShard022
import AffineShard023
import AffineShard024
import AffineShard025
import AffineShard026
import AffineShard027

namespace Affine25
rect_fork p273 0 1073741823 7 7 8 p171 p272
rect_fork p421 0 1073741823 6 6 7 p273 p420
rect_fork p645 0 1073741823 5 5 6 p421 p644
rect_fork p940 16 1022868975 5 5 6 p846 p939
rect_fork p941 0 1073741823 4 4 5 p645 p940
rect_fork p1224 8 1031528183 5 5 6 p1130 p1223
rect_fork p1380 8 1031528183 4 4 5 p1224 p1379
rect_fork p1381 0 1073741823 3 3 4 p941 p1380
rect_fork p1656 4 1035857787 5 5 6 p1572 p1655
rect_fork p1816 4 1035857787 4 4 5 p1656 p1815
rect_fork p2038 4 1035857787 3 3 4 p1816 p2037
rect_fork p2039 0 1073741823 2 2 3 p1381 p2038
rect_fork p2320 2 1038022589 5 5 6 p2236 p2319
rect_fork p2484 2 1038022589 4 4 5 p2320 p2483
rect_fork p2712 2 1038022589 3 3 4 p2484 p2711
rect_fork p2997 6 1033692985 3 3 4 p2927 p2996
rect_fork p2998 2 1038022589 2 2 3 p2712 p2997
rect_fork p2999 0 1073741823 1 1 2 p2039 p2998
rect_fork p3288 1 1039104990 5 5 6 p3188 p3287
rect_fork p3448 1 1039104990 4 4 5 p3288 p3447
rect_fork p3672 1 1039104990 3 3 4 p3448 p3671
rect_fork p3975 5 1034775386 3 3 4 p3899 p3974
rect_fork p3976 1 1039104990 2 2 3 p3672 p3975
rect_fork p4281 3 1036940188 3 3 4 p4207 p4280
rect_fork p4367 3 1036940188 2 2 3 p4281 p4366
rect_fork p4368 1 1039104990 1 1 2 p3976 p4367
theorem rootChecked : search 0 (BitVec.allOnes 30) allRows = true := by
  exact stitch 0#25 1073741823#30 0 (remaining 1) p2999 p4368
end Affine25
