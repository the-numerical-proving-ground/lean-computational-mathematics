/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerInverseCriteria
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Symmetry Power Inverse specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Exterior and symmetric powers of inverse operators act as mutual inverses. -/
def symmetryPowerInverse : Prop :=
  InverseCriteria.symmetryPowerInverse.{u}

end NumStability.OperatorTheory.Specifications
