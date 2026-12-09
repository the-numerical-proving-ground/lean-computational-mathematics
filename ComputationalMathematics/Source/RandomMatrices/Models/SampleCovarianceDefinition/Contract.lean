import ComputationalMathematics.HDP.Vector.CovarianceEstimation

/-!
# Sample-covariance definition
-/

noncomputable section

namespace NumStability.HDP.Contract

/-- the sample covariance is the average of the
sample outer products. -/
theorem sample_covariance_definition {m n : ℕ}
    (X : Fin m → Fin n → ℝ) (a b : Fin n) :
    NumStability.HDP.Vector.Covariance.sampleCovariance X a b =
      (m : ℝ)⁻¹ * ∑ i, X i a * X i b := rfl

end NumStability.HDP.Contract
