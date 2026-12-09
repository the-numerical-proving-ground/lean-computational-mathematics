import ComputationalMathematics.Source.RandomVectors.Geometry.CoordinateDistribution.Signature

/-! contract for the coordinate-distribution definition in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the coordinate distribution chooses
uniformly among the vectors `√n eᵢ`.  The canonical witness chooses the index
itself from the uniform law on `Fin n`. -/
theorem coordinate_distribution :
    coordinate_distribution__contract_type := by
  intro n _
  refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
  rfl

set_option linter.style.nameCheck false in
theorem coordinate_distribution__contract :
    coordinate_distribution__contract_type :=
  coordinate_distribution


end NumStability.HDP.Contract
