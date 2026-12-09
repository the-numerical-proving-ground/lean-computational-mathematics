/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.EigenmodeWaves
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ConstantLinearSystem

/-!
# Eigenvalues as wave speeds



-/

namespace NumStability

/-- A mode carried by an eigenvector of the coefficient matrix solves the
constant system as a translated profile whose speed is the corresponding
eigenvalue. -/
theorem eigenvaluesAreWaveSpeeds
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    {profile : ℝ → ℝ} {profile' speed : ℝ}
    (eigenvector : Fin m → ℝ) (x t : ℝ)
    (heigen : coefficient.mulVec eigenvector = speed • eigenvector)
    (hprofile : HasDerivAt profile profile' (x - speed * t)) :
    constantLinearSystemAt
      (eigenmodeTravelingWave profile speed eigenvector)
      coefficient x t :=
  eigenmodeTravelingWave_isConstantCoefficientSolutionAt
    coefficient eigenvector x t heigen hprofile

end NumStability
