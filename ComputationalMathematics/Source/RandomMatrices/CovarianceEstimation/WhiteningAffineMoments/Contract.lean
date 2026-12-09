import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.WhiteningAffineMoments.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- subtracting the mean and applying the
inverse positive-semidefinite square root of an invertible covariance matrix
produces a centered isotropic random vector. -/
theorem whitening_affine_moments : whitening_affine_moments_contract_type := by
  intro n Ω _ μ _ X m S B hX hMean hCov _ hSunit hB hBB
  have hBBunit : IsUnit (B * B) := hBB.symm ▸ hSunit
  have hBunit : IsUnit B := isUnit_of_mul_isUnit_left hBBunit
  exact NumStability.HDP.Vector.centered_isotropic_centeredLinearTransform_inverse
    m B X hX hMean (hCov.trans hBB.symm) hB hBunit

set_option linter.style.nameCheck false in
theorem whitening_affine_moments_contract : whitening_affine_moments_contract_type :=
  whitening_affine_moments


end NumStability.HDP.Contract
