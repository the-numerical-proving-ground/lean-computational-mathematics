/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Elasticity.PlaneShearStressModel
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ShearWaveKinematicsModel
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Shear stress-velocity state and coefficient matrix
-/

namespace NumStability.ConservationLaws

/-- The coefficient matrix in. -/
noncomputable def shearWaveStressVelocityMatrix
    (shearModulus density : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -shearModulus; -(1 / density), 0]

/-- The state order in the equation: shear stress then vertical velocity. -/
noncomputable def shearWaveStressVelocityState
    (W : ℝ → ℝ → ℝ) (shearModulus x t : ℝ) : Fin 2 → ℝ :=
  ![planeShearStress shearModulus (shearWaveStrain W) x t,
    shearWaveVelocity W x t]

end NumStability.ConservationLaws
