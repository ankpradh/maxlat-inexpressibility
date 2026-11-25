module

public import STL.Continuous

/-!
# Delay sets appearing in STL formulas

`TemporalEF.delays` lists the delay set of every until in a formula, and
`Formula.delays` is the same function in the formula namespace.
The list does not depend on any game or restriction on delay sets.
-/

@[expose] public section

namespace STL

namespace TemporalEF

def delays : Formula → List (Set ℝ)
  | .atom _ | .top => []
  | .neg φ => delays φ
  | .and φ ψ => delays φ ++ delays ψ
  | .until I φ ψ => I :: (delays φ ++ delays ψ)

end TemporalEF

namespace Formula

export TemporalEF (delays)

end Formula

end STL
