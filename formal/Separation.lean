import SepTable

namespace P8

/-- All ordered pairs outside the named blocks are separated at size at most
eight. Both counts are certified directly against the exact descent-top fiber. -/
theorem separation : SeparationTarget :=
  fun _ _ hp hq h => (Sep.complete Sep.matrix (Sep.mem_patterns hp)
    (Sep.mem_patterns hq)).resolve_left h

end P8
