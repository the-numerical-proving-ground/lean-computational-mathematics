/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.RealEigenbasisDiagonalization

/-!
# Hyperbolicity and real diagonalization in

The source recalls the
hyperbolicity condition and writes the coefficient matrix in
its ordered real eigenbasis. The diagonalization calculation is reused from
the formalization.
-/

namespace NumStability

/-- A constant real matrix is hyperbolic exactly when it has a complete real
eigenbasis, whose column matrix gives the representation in the relation. -/
theorem hyperbolicMatrix_diagonalization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (coefficient : Matrix ι ι ℝ) :
    IsRealHyperbolicMatrix coefficient ↔
      ∃ (eigenvalues : ι → ℝ)
          (eigenbasis : Module.Basis ι ℝ (ι → ℝ)),
        (∀ p, coefficient.mulVec (eigenbasis p) =
          eigenvalues p • eigenbasis p) ∧
        (let R := (Pi.basisFun ℝ ι).toMatrix eigenbasis
         coefficient = R * Matrix.diagonal eigenvalues * R⁻¹) := by
  constructor
  · rintro ⟨eigenvalues, eigenbasis, heigen⟩
    refine ⟨eigenvalues, eigenbasis, heigen, ?_⟩
    exact (ConservationLaws.realEigenbasisDiagonalization
      coefficient eigenvalues eigenbasis heigen).2
  · rintro ⟨eigenvalues, eigenbasis, heigen, _⟩
    exact ⟨eigenvalues, eigenbasis, heigen⟩


end NumStability
