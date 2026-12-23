/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorBasis
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.SymmetricBasisProductInnerSpec

/-! # Symmetric Basis Product Inner -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in
theorem symmetricBasisProductInner_proof : Specifications.symmetricBasisProductInner.{u} := by
  classical
  intro H _ _ _ n k hk b
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
  let S := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin k) H))
  let B := PiTensorProduct.symmetricTensorOrthonormalBasis b k
  let w := Specifications.symmetricBasisVector (k := k) b
  have hv (f : Specifications.SymmetricBasisIndex n k) :
      (B f : PiTensorProduct ℂ (fun _ : Fin k => H)) = w f :=
    PiTensorProduct.symmetricTensorOrthonormalBasis_apply b k f
  have hm (f : Specifications.SymmetricBasisIndex n k) : w f ∈ S := by
    rw [← hv]
    exact (B f).property
  refine ⟨?_, ?_⟩
  · intro f g
    change PiTensorProduct.productInner (w f) (w g) = _
    rw [← PiTensorProduct.inner_eq_productInner, ← hv, ← hv]
    exact B.inner_eq_ite f g
  · change Submodule.span ℂ (Set.range w) = S
    apply (Submodule.span_range_subtype_eq_top_iff S hm).mp
    have he : (fun f => (⟨w f, hm f⟩ : S)) = B := by
      funext f
      apply Subtype.ext
      exact (hv f).symm
    rw [he]
    exact B.toBasis.span_eq

end NumStability.OperatorTheory
