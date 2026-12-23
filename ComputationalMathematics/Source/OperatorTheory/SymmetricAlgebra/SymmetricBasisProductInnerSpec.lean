/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerCoordinates
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerMatrix

/-! # Symmetric Basis Product Inner specification -/

set_option autoImplicit false
noncomputable section

namespace NumStability.OperatorTheory.Specifications

universe u

/-- Weakly increasing indices for the symmetric tensor basis. -/
abbrev SymmetricBasisIndex (n k : ℕ) := { f : Fin k → Fin n // Monotone f }

/-- Symmetrized product vector normalized by its index multiplicities. -/
def symmetricBasisVector {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n k : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) (f : SymmetricBasisIndex n k) :
    PiTensorProduct ℂ (fun _ : Fin k => H) :=
  (PiTensorProduct.symmetricBasisVector b k f).val

/-- Orthonormality and spanning of the product-pairing basis of the symmetric subspace. -/
def symmetricBasisProductInner : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n k : ℕ), 0 < k → ∀ b : OrthonormalBasis (Fin n) ℂ H,
      (∀ f g : SymmetricBasisIndex n k,
        PiTensorProduct.productInner (symmetricBasisVector b f) (symmetricBasisVector b g) =
          if f = g then 1 else 0) ∧
      Submodule.span ℂ (Set.range (symmetricBasisVector (k := k) b)) =
        Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin k) H))

end NumStability.OperatorTheory.Specifications
