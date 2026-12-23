/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Operators from a finite definite inner-product core

The core determines the norm and inner-product structure used for adjoints and
positive operators. Finite dimension is an algebraic assumption on the module.
These named constructions preserve the original vector space and introduce no
additional choice of inner product or norm.
-/

set_option autoImplicit false
noncomputable section
namespace NumStability.FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The ordinary inner-product structure for the core-induced norm. -/
@[instance_reducible] def innerProductSpace (c : InnerProductSpace.Core ℂ H) :
    letI := c.toNormedAddCommGroup
    InnerProductSpace ℂ H :=
  letI : InnerProductSpace.Core ℂ H := c
  letI := c.toNormedAddCommGroup
  InnerProductSpace.ofCore c.toCore

variable [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite-dimensional adjoint for the prescribed core-induced structure. -/
def adjoint (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  LinearMap.adjoint A

set_option backward.isDefEq.respectTransparency false in
/-- Positive semidefiniteness on every vector for the prescribed core inner product. -/
def isPositive (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) : Prop :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  LinearMap.IsPositive A
end NumStability.FiniteCoreOperators
