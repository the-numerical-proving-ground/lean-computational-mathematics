/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorScalarActions

/-! # Multifactor Quotient Coherence -/

set_option autoImplicit false
noncomputable section

universe u

namespace NumStability.OperatorTheory
open Specifications.NamedMultifactor

variable {k : ℕ} (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

theorem namedClassOf_eq_iff_difference_mem (E D : Representatives H) :
    classOf H E = classOf H D ↔ E - D ∈ tensorRelations H :=
  Submodule.Quotient.eq (tensorRelations H)

theorem namedSameRepresentedTensor_iff_difference_mem (E D : Representatives H) :
    sameRepresentedTensor H E D ↔ E - D ∈ PiTensorPresentation.relationSpan ℂ H :=
  namedClassOf_eq_iff_difference_mem H E D

theorem namedElementaryClass_explicit_smul_slot
    (m : Tuple H) (i : Fin k) (c : ℂ) (x : H i) :
    elementaryClass H
        (Function.update m i
          (SMul.smul (self := (inferInstance : Module ℂ (H i)).toDistribMulAction.toMulAction.toSMul)
            c x)) =
      SMul.smul (self := (Submodule.Quotient.module (tensorRelations H)).toDistribMulAction.toMulAction.toSMul)
        c (elementaryClass H (Function.update m i x)) :=
  namedElementaryClass_smul_slot m i c x

end NumStability.OperatorTheory
