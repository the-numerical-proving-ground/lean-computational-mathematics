/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Elasticity.PWaveCoefficientModel
import ComputationalMathematics.Source.ConservationLaws.Elasticity.PlaneNormalStressModel

/-!
# Constant P-wave stress-velocity state and coefficient matrix

The state order and signs follow. The Lamé parameters and
density are constants of a homogeneous material.
-/

namespace NumStability.ConservationLaws

/-- The coefficient matrix for normal stress and material velocity. -/
noncomputable def pWaveStressVelocityMatrix
    (lameLambda shearModulus density : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(lameLambda + 2 * shearModulus); -(1 / density), 0]

/-- The result uses normal stress before material velocity. -/
noncomputable def pWaveStressVelocityState
    (X : ℝ → ℝ → ℝ) (lameLambda shearModulus x t : ℝ) : Fin 2 → ℝ :=
  ![planeNormalStress lameLambda shearModulus (longitudinalStrain X) x t,
    longitudinalMaterialVelocity X x t]

end NumStability.ConservationLaws
