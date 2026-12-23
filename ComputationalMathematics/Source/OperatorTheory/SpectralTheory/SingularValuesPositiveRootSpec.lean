/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.PositiveSquareRoot

/-! # Singular Values Positive Root specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Ordered singular values from the full spectrum of the positive square root of the Gram operator. -/
noncomputable def singularValuesPositiveRootChoice : Prop := by
  classical
  exact ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    let G := (LinearMap.adjoint A).comp A
    let P := NumStability.positiveSquareRoot G
      (LinearMap.isPositive_adjoint_comp_self A)
    let hs : P.IsPositive := NumStability.positiveSquareRoot_isPositive G
      (LinearMap.isPositive_adjoint_comp_self A)
    let s : Fin (Module.finrank ℂ H) → ℝ := hs.isSymmetric.eigenvalues rfl
    (∀ i : Fin (Module.finrank ℂ H), 0 ≤ s i) ∧
      Antitone s ∧
      ∀ μ : ℂ,
        (Finset.univ.filter (fun i : Fin (Module.finrank ℂ H) =>
          (s i : ℂ) = μ)).card =
            Module.finrank ℂ (Module.End.eigenspace P μ)

end NumStability.OperatorTheory.Specifications
