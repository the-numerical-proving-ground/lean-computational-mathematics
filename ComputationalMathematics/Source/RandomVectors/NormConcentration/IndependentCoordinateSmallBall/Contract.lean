import ComputationalMathematics.HDP.Vector.SmallBall
import ComputationalMathematics.Source.RandomVectors.NormConcentration.IndependentCoordinateSmallBall.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- The coordinate density bound by one is
encoded extensionally as domination of each coordinate law by Lebesgue measure. -/
theorem independent_coordinate_small_ball : independent_coordinate_small_ball_contract_type :=
  NumStability.HDP.Vector.SmallBall.euclideanNorm_smallBall

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem independent_coordinate_small_ball_contract :
    independent_coordinate_small_ball_contract_type :=
  independent_coordinate_small_ball


end NumStability.HDP.Contract
