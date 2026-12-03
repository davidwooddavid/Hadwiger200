import HadwigerConstant.Graph.FractionalDual
import HadwigerConstant.Graph.FractionalChromaticNumber

/-! The weak-duality half of paper `pre:fractionaldual`, now expressed
using the attained actual fractional chromatic number. Strong duality is
proved in HadwigerConstant.Graph.FractionalStrongDuality, and rational
optimal weights in HadwigerConstant.Graph.RationalFractionalColoring. -/

namespace HadwigerConstant.Graph

open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every feasible vertex-dual weighting is bounded by the actual primal minimum. -/
theorem FractionalDualWeights.total_le_fractionalChromaticNumber
    (d : FractionalDualWeights G) : d.total ≤ fractionalChromaticNumber G :=
  d.weak_duality (minimumFractionalColoring G)

end HadwigerConstant.Graph
