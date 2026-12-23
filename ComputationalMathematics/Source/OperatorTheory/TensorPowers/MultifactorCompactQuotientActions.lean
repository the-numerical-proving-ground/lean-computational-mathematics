/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorQuotientCoherence

/-! # Multifactor Compact Quotient Actions -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory
open Specifications.NamedMultifactor

variable {k : ℕ} (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

/-- Complex scalar action on an individual factor. -/
@[instance_reducible] def factorModuleScalar (i : Fin k) : SMul ℂ (H i) :=
  (inferInstance : Module ℂ (H i)).toDistribMulAction.toMulAction.toSMul

/-- Complex scalar action inherited from the quotient of representatives. -/
@[instance_reducible] def directQuotientScalar : SMul ℂ (Tensor H) :=
  Submodule.Quotient.instSMul (tensorRelations H)

/-- Complex scalar action obtained from the module structure of the tensor quotient. -/
@[instance_reducible] def quotientModuleScalar : SMul ℂ (Tensor H) :=
  (Submodule.Quotient.module (tensorRelations H)).toDistribMulAction.toMulAction.toSMul

theorem classOf_explicit_scalar (c : ℂ) (E : Representatives H) :
    SMul.smul (self := directQuotientScalar H) c (classOf H E) = classOf H (c • E) :=
  rfl

theorem elementaryClass_explicit_slot_scalar
    (m : Tuple H) (i : Fin k) (c : ℂ) (x : H i) :
    elementaryClass H (Function.update m i (SMul.smul (self := factorModuleScalar H i) c x)) =
      SMul.smul (self := quotientModuleScalar H) c (elementaryClass H (Function.update m i x)) :=
  namedElementaryClass_explicit_smul_slot H m i c x

end NumStability.OperatorTheory
