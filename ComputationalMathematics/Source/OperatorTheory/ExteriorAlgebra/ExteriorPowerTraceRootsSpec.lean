/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.ExteriorRestrictionTrace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # Exterior Power Trace Roots specification -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Elementary symmetric function of the characteristic roots with multiplicities. -/
def characteristicRootElementary {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H] [Module.Finite 𝕜 H]
    (k : ℕ) (A : H →ₗ[𝕜] H) : 𝕜 :=
  A.charpoly.roots.esymm k

/-- Trace of an exterior power expressed in terms of characteristic roots. -/
def exteriorPowerTraceRoots : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    PiTensorProduct.exteriorRestrictionTrace k A = characteristicRootElementary k A

end NumStability.OperatorTheory.Specifications
