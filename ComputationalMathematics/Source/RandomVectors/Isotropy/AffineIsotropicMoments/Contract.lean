import ComputationalMathematics.Source.RandomVectors.Isotropy.AffineIsotropicMoments.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- applying the affine map `m + BZ`
to a centered isotropic vector gives mean `m` and covariance `S` when the
positive-semidefinite factor `B` squares to `S`. -/
theorem affine_isotropic_moments : affine_isotropic_moments_contract_type := by
  intro n Ω _ μ _ Z m S B hZ hMean hIso _ hB hBB
  have h := NumStability.HDP.Vector.mean_covariance_affineTransform_of_centered_isotropic
    m B Z hZ hMean hIso hB
  exact ⟨h.1, h.2.trans hBB⟩

set_option linter.style.nameCheck false in
theorem affine_isotropic_moments_contract : affine_isotropic_moments_contract_type :=
  affine_isotropic_moments


end NumStability.HDP.Contract
