/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorTensorOperands

/-! # Multifactor Scalar Actions -/

set_option autoImplicit false
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory
open Specifications.NamedMultifactor MultilinearForms

variable {k : ℕ} {H : Fin k → Type u} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

theorem namedElementaryClass_smul_slot
    (m : Tuple H) (i : Fin k) (c : ℂ) (x : H i) :
    elementaryClass H (Function.update m i (c • x)) =
      c • elementaryClass H (Function.update m i x) :=
  (PiTensorPresentation.elementary ℂ H).map_update_smul m i c x

end NumStability.OperatorTheory
