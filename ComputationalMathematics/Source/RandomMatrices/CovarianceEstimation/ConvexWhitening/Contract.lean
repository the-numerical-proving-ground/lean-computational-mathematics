import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.ConvexWhitening.Signature

/-! Source-facing contract for whitening a uniform convex-body law. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- after centering a uniform convex-body
random vector, applying the inverse positive-semidefinite covariance factor
produces a centered isotropic vector. -/
theorem convex_whitening :
    convex_whitening__contract_type := by
  intro n Ω _ μ _ X K S B _ hX hMean hCov _ hSunit hB hBB
  have hBBunit : IsUnit (B * B) := hBB.symm ▸ hSunit
  have hBunit : IsUnit B := isUnit_of_mul_isUnit_left hBBunit
  exact NumStability.HDP.Vector.centered_isotropic_centeredLinearTransform_inverse
    0 B X hX hMean (hCov.trans hBB.symm) hB hBunit

set_option linter.style.nameCheck false in
theorem convex_whitening__contract :
    convex_whitening__contract_type :=
  convex_whitening


end NumStability.HDP.Contract
