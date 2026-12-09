/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Geometry.InfinitesimalRotationTarget

/-!
# Skew rotation matrix
-/

namespace NumStability.ConservationLaws

/-- The infinitesimal rotation has zero diagonal and opposite
off-diagonal components. -/
theorem infinitesimalRotationFormula : infinitesimalRotationTarget := by
  intro X Y x y t hXx hXy hYx hYy
  dsimp only
  let G := displacementGradient X Y x y t
  change infinitesimalRotation G =
    !![0, (G 0 1 - G 1 0) / 2;
       -((G 0 1 - G 1 0) / 2), 0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [infinitesimalRotation, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.transpose_apply] <;> ring

end NumStability.ConservationLaws
