import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs

/-!
# Spectral functions of real symmetric matrices

A scalar function `f : ℝ → ℝ` is applied to a real symmetric matrix `X` with orthonormal
spectral decomposition `(λ, U)` through the finite sum `f(X) = ∑ᵢ f(λᵢ) uᵢ uᵢᵀ`, where `uᵢ` are
the columns of `U`. The statement says that for every such decomposition this sum is a spectral
image of `X` under `f`. Independence of the chosen decomposition is a separate result.
-/

noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- For every orthonormal spectral decomposition, the finite spectral sum is a spectral image
of `X` under `f`; uniqueness of the image is not part of this statement. -/
def spectralMatrixFunctionStatement : Prop :=
  ∀ (n : ℕ) (f : ℝ → ℝ) (X : RealMatrix n) (lam : Fin n → ℝ) (U : RealMatrix n),
    RawSpectralData X lam U → RawSpectralImage X f (RawSpectralSum f lam U)

end NumStability.HDP.Contract
