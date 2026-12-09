/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.PistonWaveBoundary

/-!
# The slow pressure and velocity fields

/. These fields are the macroscopic profiles
. The separate wave calculation must still establish
that they arise by averaging its rapidly reflected acoustic solution.
-/

namespace NumStability

/-- The pressure profile predicted by slow compression. -/
@[nolint unusedArguments]
def slowPressure
    (bulkModulus initialPressure epsilon : ℝ) (_x t : ℝ) : ℝ :=
  initialPressure + epsilon * t * bulkModulus

/-- The affine velocity profile from piston speed to a stationary wall. -/
@[nolint unusedArguments]
def slowVelocity
    (epsilon : ℝ) (x _t : ℝ) : ℝ :=
  epsilon * (1 - x)

theorem slowPressure_uniform
    (bulkModulus initialPressure epsilon x y t : ℝ) :
    slowPressure bulkModulus initialPressure epsilon x t =
      slowPressure bulkModulus initialPressure epsilon y t :=
  rfl

theorem slowVelocity_boundary
    (epsilon t : ℝ) :
    slowVelocity epsilon 0 t = epsilon ∧
      slowVelocity epsilon 1 t = 0 := by
  simp [slowVelocity]

theorem slowField_acoustics
    (bulkModulus density initialPressure epsilon x t : ℝ) :
    IsLinearAcousticsSolutionAt
      (slowPressure bulkModulus initialPressure epsilon)
      (slowVelocity epsilon)
      bulkModulus density x t := by
  refine ⟨epsilon * bulkModulus, 0, 0, -epsilon, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [slowPressure] using!
      (((hasDerivAt_id t).const_mul epsilon).mul_const bulkModulus).const_add initialPressure
  · simpa [slowPressure] using
      (hasDerivAt_const x (initialPressure + epsilon * t * bulkModulus))
  · simpa [slowVelocity] using
      (hasDerivAt_const t (epsilon * (1 - x)))
  · simpa [slowVelocity] using!
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul epsilon
  · ring
  · ring


end NumStability
