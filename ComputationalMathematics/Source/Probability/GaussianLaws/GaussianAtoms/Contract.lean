import ComputationalMathematics.Source.Probability.GaussianLaws.GaussianAtoms.Signature
import ComputationalMathematics.HDP.Scalar.GaussianAtoms

/-! contract for the Gaussian-atom display. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.LimitTheorems

/-- continuity of the standard normal law gives
`P {g = 0} = 0`. -/
theorem gaussian_atom :
    standardNormalLaw {0} = 0 :=
  NumStability.HDP.Scalar.GaussianAtoms.standardNormalLaw_singleton 0

/-- The implementation inhabits the frozen source-facing signature. -/
theorem gaussian_atom_contract :
    gaussian_atom_contract_type :=
  gaussian_atom

end NumStability.HDP.Contract
