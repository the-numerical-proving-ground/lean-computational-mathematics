/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAcoustics

/-!
# Coupled acoustics and passive-tracer advection

The three-component
coefficient matrix combines convected acoustics with a passive tracer.
Its block structure is proved equivalent to the two established pointwise
solution predicates.
-/

namespace NumStability

/-- The coefficient matrix of. -/
noncomputable def coupledAcousticsMatrix
    (bulkModulus density backgroundVelocity : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![backgroundVelocity, bulkModulus, 0;
     density⁻¹, backgroundVelocity, 0;
     0, 0, backgroundVelocity]

/-- Package pressure, velocity, and tracer in the source's component order. -/
def coupledAcousticsState
    (pressure velocity tracer : ℝ → ℝ → ℝ) :
    ℝ → ℝ → (Fin 3 → ℝ) :=
  fun x t => ![pressure x t, velocity x t, tracer x t]

/-- Matrix multiplication exposes the two acoustic rows and one tracer row. -/
theorem coupledAcousticsMatrix_mulVec
    (bulkModulus density backgroundVelocity p u φ : ℝ) :
    (coupledAcousticsMatrix bulkModulus density backgroundVelocity).mulVec
      ![p, u, φ] =
      ![backgroundVelocity * p + bulkModulus * u,
        density⁻¹ * p + backgroundVelocity * u,
        backgroundVelocity * φ] := by
  funext i
  fin_cases i <;>
    simp [coupledAcousticsMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

/-- The coupled matrix PDE is equivalent pointwise to convected acoustics
and independent tracer advection. -/
theorem coupledAcoustics_decouples
    (pressure velocity tracer : ℝ → ℝ → ℝ)
    (bulkModulus density backgroundVelocity x t : ℝ)
    (hdensity : density ≠ 0) :
    IsConstantCoefficientLinearSystemSolutionAt
      (coupledAcousticsState pressure velocity tracer)
      (coupledAcousticsMatrix bulkModulus density backgroundVelocity) x t ↔
    IsConvectedLinearAcousticsSolutionAt pressure velocity
      bulkModulus density backgroundVelocity x t ∧
    IsLinearAdvectionSolutionAt tracer backgroundVelocity x t := by
  constructor
  · rintro ⟨qt, qx, ht, hx, hresidual⟩
    constructor
    · refine ⟨qt 0, qx 0, qt 1, qx 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [coupledAcousticsState] using (hasDerivAt_pi.mp ht 0)
      · simpa [coupledAcousticsState] using (hasDerivAt_pi.mp hx 0)
      · simpa [coupledAcousticsState] using (hasDerivAt_pi.mp ht 1)
      · simpa [coupledAcousticsState] using (hasDerivAt_pi.mp hx 1)
      · have h := congrFun hresidual (0 : Fin 3)
        simp [coupledAcousticsMatrix, dotProduct,
          Fin.sum_univ_succ] at h
        linear_combination h
      · have h := congrFun hresidual (1 : Fin 3)
        simp [coupledAcousticsMatrix, dotProduct,
          Fin.sum_univ_succ] at h
        field_simp [hdensity] at h ⊢
        linear_combination h
    · refine ⟨qt 2, qx 2, ?_, ?_, ?_⟩
      · simpa [coupledAcousticsState] using (hasDerivAt_pi.mp ht 2)
      · simpa [coupledAcousticsState] using (hasDerivAt_pi.mp hx 2)
      · have h := congrFun hresidual (2 : Fin 3)
        simpa [coupledAcousticsMatrix, dotProduct,
          Fin.sum_univ_succ, smul_eq_mul] using h
  · rintro ⟨⟨pt, px, ut, ux, hpt, hpx, hut, hux, hpressure, hvelocity⟩,
      ⟨φt, φx, hφt, hφx, htracer⟩⟩
    refine ⟨![pt, ut, φt], ![px, ux, φx], ?_, ?_, ?_⟩
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [coupledAcousticsState] using hpt
      · simpa [coupledAcousticsState] using hut
      · simpa [coupledAcousticsState] using hφt
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [coupledAcousticsState] using hpx
      · simpa [coupledAcousticsState] using hux
      · simpa [coupledAcousticsState] using hφx
    · funext i
      fin_cases i
      · simp [coupledAcousticsMatrix]
        linear_combination hpressure
      · simp [coupledAcousticsMatrix]
        field_simp [hdensity] at hvelocity ⊢
        linear_combination hvelocity
      · simpa [coupledAcousticsMatrix, Fin.sum_univ_succ,
          smul_eq_mul, mul_comm] using htracer


end NumStability
