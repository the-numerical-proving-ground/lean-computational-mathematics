import ComputationalMathematics.HDP.Vector.PlaneDirections

/-! Frozen signature for the mean planar direction-angle claim in. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def plane_angle_mean__contract_type : Prop :=
  (∫ z : AddCircle Real.pi × AddCircle Real.pi,
      dist z.1 z.2
        ∂NumStability.HDP.Vector.planeDirectionMeasure.prod
          NumStability.HDP.Vector.planeDirectionMeasure) =
    Real.pi / 4


end NumStability.HDP.Contract
