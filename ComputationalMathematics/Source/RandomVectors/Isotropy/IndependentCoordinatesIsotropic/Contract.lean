import ComputationalMathematics.Source.RandomVectors.Isotropy.IndependentCoordinatesIsotropic.Signature

/-! contract for the independent-coordinate isotropy claim in. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

/-- independent zero-mean, unit-variance
coordinates form an isotropic random vector. -/
theorem independent_coordinates_isotropic :
    independent_coordinates_isotropic__contract_type := by
  intro n Ω _ μ _ X hLp hProductLaw hMean hBookVar
  exact NumStability.HDP.Vector.Isotropy.isIsotropic_of_iIndepFun_mean_zero_variance_one
    hLp ((iIndepFun_iff_map_fun_eq_pi_map fun i => (hLp i).aemeasurable).2 hProductLaw)
    hMean fun i => by
      rw [variance_eq_integral (hLp i).aemeasurable]
      simpa [NumStability.HDP.Scalar.Preliminaries.variance,
        NumStability.HDP.Scalar.Preliminaries.expectation] using hBookVar i

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem independent_coordinates_isotropic__contract :
    independent_coordinates_isotropic__contract_type :=
  independent_coordinates_isotropic


end NumStability.HDP.Contract
