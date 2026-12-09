/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.PlaneWaveDecouplingTarget
import ComputationalMathematics.Source.ConservationLaws.Elasticity.PWaveMatrixSystem
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ShearWaveMatrixSystem
import ComputationalMathematics.Source.ConservationLaws.Elasticity.PWaveEigenvalues
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ShearWaveEigenvalues
import ComputationalMathematics.Analysis.PartialDifferentialEquations.BlockDiagonalLinearSystem
import Mathlib.Tactic

/-!
# P/S decoupling for a plane elastic wave
-/

namespace NumStability.ConservationLaws

/-- Isotropic Hooke stress has separate normal and shear columns under the
one-dimensional plane-wave strain, and the resulting joint system splits. -/
theorem planeWaveDecoupling : planeWaveDecouplingTarget := by
  refine ⟨?_, pWaveMatrixSystem, shearWaveMatrixSystem, ?_,
    pWaveEigenvalues, shearWaveEigenvalues⟩
  · intro lameLambda shearModulus extensionStrain shearStrain
    constructor
    · simp [elasticPlaneWaveStress, elasticPlaneWaveStrain,
        Matrix.one_apply]
      ring
    · simp [elasticPlaneWaveStress, elasticPlaneWaveStrain,
        Matrix.one_apply]
  · intro X W lameLambda shearModulus density x t _ _ _
    simpa [elasticPlaneWaveState, elasticPlaneWaveCoefficientMatrix] using!
      (NumStability.isConstantCoefficientLinearSystemSolutionAt_fromBlocks_iff
        (pWaveStrainVelocityState X) (shearWaveStrainVelocityState W)
        (pWaveCoefficientMatrix lameLambda shearModulus density)
        (shearWaveCoefficientMatrix shearModulus density) x t)

end NumStability.ConservationLaws
