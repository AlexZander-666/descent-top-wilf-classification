import Marked
import Zhang
import Zhou
import Separation

namespace P8

/-- Classification for all pairs of four-letter permutations, for every size
    and every prescribed set of descent-top labels, using the original Fiber. -/
theorem classification : ClassificationTarget :=
  reduction marked zhangZhao zhouZangYan separation

end P8
