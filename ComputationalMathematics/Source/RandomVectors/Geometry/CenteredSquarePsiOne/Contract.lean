import ComputationalMathematics.HDP.Vector.NormConcentration
import ComputationalMathematics.Source.RandomVectors.Geometry.CenteredSquarePsiOne.Signature

/-! contract for the centered-square estimate in. -/

noncomputable section

namespace NumStability.HDP.Contract

/--  proof, a sub-Gaussian coordinate with raw
second moment one has centered square controlled in `ψ₁` by a universal
multiple of its squared `ψ₂` gauge. -/
theorem square_centering :
    square_centering__contract_type :=
  NumStability.HDP.Vector.NormConcentration.centeredSquare_psiOneGauge_le

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen centered-square signature. -/
theorem square_centering__contract :
    square_centering__contract_type :=
  square_centering


end NumStability.HDP.Contract
