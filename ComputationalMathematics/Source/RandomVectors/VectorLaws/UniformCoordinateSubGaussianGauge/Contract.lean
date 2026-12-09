import ComputationalMathematics.Source.RandomVectors.VectorLaws.UniformCoordinateSubGaussianGauge.Signature

/-! `ψ₂` norm of the coordinate distribution. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- The coordinate distribution has vector `ψ₂` norm comparable to
`sqrt (n / log n)` with dimension-free positive constants. -/
theorem uniform_coordinate_sub_gaussian_gauge : uniform_coordinate_sub_gaussian_gauge_contract_type := by
  refine ⟨1 / Real.sqrt 2, 1, by positivity, by positivity, ?_⟩
  intro n _ hn
  rw [NumStability.HDP.Vector.CoordinateDistribution.coordinateDistribution_psiTwoNorm_exact]
  have hcomp :=
    NumStability.HDP.Vector.CoordinateDistribution.coordinatePsiTwoScale_comparable hn
  constructor
  · exact ENNReal.ofReal_mono hcomp.1
  · simpa using ENNReal.ofReal_mono hcomp.2

set_option linter.style.nameCheck false in
theorem uniform_coordinate_sub_gaussian_gauge_contract : uniform_coordinate_sub_gaussian_gauge_contract_type :=
  uniform_coordinate_sub_gaussian_gauge


end NumStability.HDP.Contract
