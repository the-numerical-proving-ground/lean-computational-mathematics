/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.ExteriorLineDefinitions
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import Mathlib.LinearAlgebra.Trace
import Mathlib.Util.TermReduce

/-! # Ordinary trace on the full normalized exterior restriction -/

set_option autoImplicit false
noncomputable section

namespace PiTensorProduct

/-- Span of the normalized alternating tensors of degree `k`. -/
abbrev NormalizedExteriorSpan (k : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] :=
  delta% normalizedExteriorSpan H k

/-- The ordinary trace of the actual factorwise restriction to the full normalized span. -/
def exteriorRestrictionTrace {H : Type*} [AddCommGroup H] [Module ℂ H]
    (k : ℕ) (A : H →ₗ[ℂ] H) : ℂ :=
  LinearMap.trace ℂ (NormalizedExteriorSpan k H) (exteriorTensorMap A)

end PiTensorProduct
