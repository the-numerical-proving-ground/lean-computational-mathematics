/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.AbsoluteValue
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions

/-! # Symmetry Power Singular Values specification -/

set_option autoImplicit false
noncomputable section
universe u
open scoped BigOperators
namespace NumStability.OperatorTheory.Specifications

set_option backward.isDefEq.respectTransparency false in

/-- Singular value products indexed by increasing tuples for the exterior action. -/
def exteriorPowerSingularValues : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
    letI := NumStability.FiniteCoreOperators.tensorFiniteDimensional (H := H) (ι := Fin k)
    Finset.univ.val.map (linearMapSingularValue (PiTensorProduct.exteriorTensorMap (ι := Fin k) A)) =
      Finset.univ.val.map (fun I : {f : Fin k → Fin (Module.finrank ℂ H) // StrictMono f} =>
        ∏ j, linearMapSingularValue A (I.val j))

set_option backward.isDefEq.respectTransparency false in

/-- Singular value products indexed by weakly increasing tuples for the symmetric action. -/
def symmetricPowerSingularValues : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
    letI := NumStability.FiniteCoreOperators.tensorFiniteDimensional (H := H) (ι := Fin k)
    Finset.univ.val.map (linearMapSingularValue (PiTensorProduct.symmetricTensorMap (ι := Fin k) A)) =
      Finset.univ.val.map (fun I : {f : Fin k → Fin (Module.finrank ℂ H) // Monotone f} =>
        ∏ j, linearMapSingularValue A (I.val j))

end NumStability.OperatorTheory.Specifications
