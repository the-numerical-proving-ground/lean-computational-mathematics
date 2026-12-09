import ComputationalMathematics.HDP.Scalar.LimitTheorems

/-!
# Frozen contract signature for the Gaussian-atom display

This proof-free signature records that a standard Gaussian assigns zero
probability to the singleton at zero.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.LimitTheorems

def gaussian_atom_contract_type : Prop :=
  standardNormalLaw {0} = 0

end NumStability.HDP.Contract
