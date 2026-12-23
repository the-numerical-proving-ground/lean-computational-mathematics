/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ComputationalMathematics.Analysis.TensorProduct.PiNonzero
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Tensor Power Eigenvector specification -/

set_option autoImplicit false
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications

/-- Action on a tensor of eigenvectors with the corresponding product eigenvalue. -/
def tensorPowerEigenvector : Prop :=
  ∀ (H : Type u)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (k : ℕ), 0 < k →
    ∀ (A : H →ₗ[ℂ] H) (α : Fin k → ℂ) (u : Fin k → H),
      (∀ i : Fin k, Module.End.HasEigenvector A (α i) (u i)) →
      let T := PiTensorProduct ℂ (fun _ : Fin k => H)
      let P : T →ₗ[ℂ] T := PiTensorProduct.map (fun _ : Fin k => A)
      Module.End.HasEigenvalue P (∏ i : Fin k, α i) ∧
      Module.End.HasEigenvector P (∏ i : Fin k, α i)
        (PiTensorProduct.tprod ℂ u)

end NumStability.OperatorTheory.Specifications
