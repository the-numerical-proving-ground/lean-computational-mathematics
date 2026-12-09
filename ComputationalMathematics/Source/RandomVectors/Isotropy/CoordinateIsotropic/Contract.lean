import ComputationalMathematics.Source.RandomVectors.Isotropy.CoordinateIsotropic.Signature

/-! contract for isotropy of the coordinate distribution in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the coordinate distribution is isotropic. -/
theorem coordinate_isotropic :
    coordinate_isotropic__contract_type :=
  NumStability.HDP.Vector.CoordinateDistribution.coordinateDistributionMeasure_isIsotropic

set_option linter.style.nameCheck false in
theorem coordinate_isotropic__contract :
    coordinate_isotropic__contract_type :=
  coordinate_isotropic


end NumStability.HDP.Contract
