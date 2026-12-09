import ComputationalMathematics.Source.RandomMatrixModels.OrthogonalInvariance.GaussianQRInvariantLaws.StewartHaar.GaussianQRHaar
import ComputationalMathematics.Source.RandomMatrices.SpectralTheory.NonsingularGaussianDensity.Signature

/-! contract for. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NumStability.HDP.Contract

/-- the affine Gaussian law with mean m and
invertible covariance S has the displayed covariance-matrix density. -/
theorem nonsingular_gaussian_density : nonsingular_gaussian_density_contract_type := by
  intro n m S B _ hSunit hBpos hBB
  have hBBunit : IsUnit (B * B) := hBB.symm ▸ hSunit
  have hBunit : IsUnit B := isUnit_of_mul_isUnit_left hBBunit
  unfold NumStability.HDP.Vector.Gaussian.affineGaussianVectorMeasure
  rw [NumStability.standardGaussianVectorMeasure_eq_withDensity_volume]
  have hmeas : Measurable
      (fun z : Fin n → ℝ =>
        ENNReal.ofReal
          (∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z i))) := by
    fun_prop
  rw [NumStability.HDP.Vector.Gaussian.map_affineGaussianMap_withDensity
    m B hBunit _ hmeas]
  congr 1
  funext x
  rw [← ENNReal.ofReal_mul (by positivity :
    0 ≤ abs (Matrix.det B)⁻¹)]
  congr 1
  exact
    NumStability.HDP.Vector.Gaussian.affineStandardGaussianDensity_eq_covarianceGaussianDensity
      m x S B hSunit hBpos hBB

set_option linter.style.nameCheck false in
theorem nonsingular_gaussian_density_contract : nonsingular_gaussian_density_contract_type :=
  nonsingular_gaussian_density


end NumStability.HDP.Contract
