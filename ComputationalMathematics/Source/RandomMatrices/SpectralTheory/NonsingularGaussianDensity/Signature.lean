import ComputationalMathematics.HDP.Vector.GaussianAffine

/-! Frozen signature for the general multivariate Gaussian density in. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def nonsingular_gaussian_density_contract_type : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ)
    (S B : Matrix (Fin n) (Fin n) ℝ),
      S.PosSemidef → IsUnit S → B.PosSemidef → B * B = S →
      NumStability.HDP.Vector.Gaussian.affineGaussianVectorMeasure m B =
        (volume : Measure (Fin n → ℝ)).withDensity
          (fun x => ENNReal.ofReal
            (NumStability.HDP.Vector.Gaussian.covarianceGaussianDensity m S x))


end NumStability.HDP.Contract
