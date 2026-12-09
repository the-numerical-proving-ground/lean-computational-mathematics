/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAdvection
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ConstantLinearSystem

/-!
# Scalar Advection



one-dimensional specialization of the constant-coefficient system.
-/

namespace NumStability

/-- scalar constant-speed linear advection at `(x, t)`. -/
abbrev scalarAdvectionAt
    (q : ℝ → ℝ → ℝ) (speed x t : ℝ) : Prop :=
  IsLinearAdvectionSolutionAt q speed x t

/-- The result is exactly for a one-component state and the
one-by-one coefficient matrix `[speed]`. -/
theorem isOneDimensionalSpecialization
    (q : ℝ → ℝ → ℝ) (speed x t : ℝ) :
    constantLinearSystemAt
        (scalarAsOneComponentSystem q)
        (constantCoefficientScalarMatrix speed) x t ↔
      scalarAdvectionAt q speed x t := by
  constructor
  · rintro ⟨qt, qx, ht, hx, hresidual⟩
    refine ⟨qt 0, qx 0, ?_, ?_, ?_⟩
    · simpa [scalarAsOneComponentSystem] using (hasDerivAt_pi.mp ht 0)
    · simpa [scalarAsOneComponentSystem] using (hasDerivAt_pi.mp hx 0)
    · have hcomponent := congrFun hresidual (0 : Fin 1)
      simpa [constantCoefficientScalarMatrix, Matrix.mulVec,
        dotProduct] using hcomponent
  · rintro ⟨qt, qx, ht, hx, hresidual⟩
    refine ⟨fun _ => qt, fun _ => qx, ?_, ?_, ?_⟩
    · rw [hasDerivAt_pi]
      intro i
      simpa [scalarAsOneComponentSystem] using ht
    · rw [hasDerivAt_pi]
      intro i
      simpa [scalarAsOneComponentSystem] using hx
    · funext i
      simpa [constantCoefficientScalarMatrix, Matrix.mulVec,
        dotProduct] using hresidual

end NumStability
