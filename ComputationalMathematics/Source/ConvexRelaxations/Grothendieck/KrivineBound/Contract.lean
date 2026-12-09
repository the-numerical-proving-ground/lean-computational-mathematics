import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.KrivineBound.Signature

/-! Krivine's feature construction and the Gaussian sign identity give the
explicit Grothendieck constant `1 / β`. -/

namespace NumStability.HDP.Contract

universe u

theorem krivine_bound :
    krivine_bound__contract_type.{u} :=
  NumStability.HDP.Optimization.isGrothendieckConstant_inv_krivineBeta

set_option linter.style.nameCheck false in
theorem krivine_bound__contract :
    krivine_bound__contract_type.{u} :=
  krivine_bound


end NumStability.HDP.Contract
