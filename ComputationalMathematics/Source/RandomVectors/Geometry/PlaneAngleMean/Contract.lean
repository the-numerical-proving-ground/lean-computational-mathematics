import ComputationalMathematics.Source.RandomVectors.Geometry.PlaneAngleMean.Signature

/-! Source-facing contract for the mean planar direction-angle claim. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the mean acute angle between two
independent uniformly distributed unoriented directions in the plane is
`Real.pi / 4`. -/
theorem plane_angle_mean :
    plane_angle_mean__contract_type := by
  simpa [NumStability.HDP.Vector.acuteAngle] using!
    NumStability.HDP.Vector.integral_acuteAngle_planeDirectionMeasure_prod

set_option linter.style.nameCheck false in
theorem plane_angle_mean__contract :
    plane_angle_mean__contract_type :=
  plane_angle_mean


end NumStability.HDP.Contract
