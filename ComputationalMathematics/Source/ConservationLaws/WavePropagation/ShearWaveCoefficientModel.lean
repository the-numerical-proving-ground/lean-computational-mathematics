/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ShearWaveKinematicsModel
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# One-dimensional shear-wave coefficient matrix and state
-/

namespace NumStability.ConservationLaws

/-- The matrix in the equation, for shear strain then transverse velocity. -/
noncomputable def shearWaveCoefficientMatrix
    (shearModulus density : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(1 / 2 : ℝ); -(2 * shearModulus / density), 0]

/-- The state order in. -/
noncomputable def shearWaveStrainVelocityState
    (W : ℝ → ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  ![shearWaveStrain W x t, shearWaveVelocity W x t]

end NumStability.ConservationLaws
