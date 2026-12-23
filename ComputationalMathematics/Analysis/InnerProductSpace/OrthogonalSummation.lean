/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Summation from the Hilbert product of two subspaces -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OrthogonalSummation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The external Hilbert product of two subspaces. -/
abbrev HilbertPair (M N : Submodule ℂ H) := WithLp 2 (M × N)

/-- The linear map that forgets the Hilbert product norm. -/
def forgetHilbertPair (M N : Submodule ℂ H) : HilbertPair M N ≃ₗ[ℂ] M × N :=
  WithLp.linearEquiv 2 ℂ (M × N)

/-- Sum the two subtype inclusions in the ambient space. -/
def sumInclusions (M N : Submodule ℂ H) : M × N →ₗ[ℂ] H :=
  M.subtype.coprod N.subtype

/-- The inclusion sum on the external Hilbert product. -/
def sumLinearMap (M N : Submodule ℂ H) : HilbertPair M N →ₗ[ℂ] H :=
  (sumInclusions M N).comp (forgetHilbertPair M N).toLinearMap

/-- The function underlying the inclusion sum. -/
def sumFunction (M N : Submodule ℂ H) : HilbertPair M N → H :=
  (sumLinearMap M N).toFun

/-- The ambient sum of a pair of subtype values. -/
def pairValue {M N : Submodule ℂ H} (p : M × N) : H :=
  p.1.val + p.2.val

/-- The ambient sum of the components of the Hilbert pair. -/
def hilbertPairValue {M N : Submodule ℂ H} (p : HilbertPair M N) : H :=
  pairValue (WithLp.ofLp p)

theorem sumFunction_apply (M N : Submodule ℂ H) (p : HilbertPair M N) :
    sumFunction M N p = hilbertPairValue p :=
  rfl

theorem sumFunction_eq_orthogonalDecomposition [FiniteDimensional ℂ H] (M : Submodule ℂ H) :
    sumFunction M Mᗮ = M.orthogonalDecomposition.symm :=
  rfl

theorem sumFunction_isometry [FiniteDimensional ℂ H] (M : Submodule ℂ H) :
    Isometry (sumFunction M Mᗮ) := by
  rw [sumFunction_eq_orthogonalDecomposition]
  exact M.orthogonalDecomposition.symm.isometry

theorem sumFunction_bijective [FiniteDimensional ℂ H] (M : Submodule ℂ H) :
    Function.Bijective (sumFunction M Mᗮ) := by
  rw [sumFunction_eq_orthogonalDecomposition]
  exact M.orthogonalDecomposition.symm.bijective

end NumStability.OrthogonalSummation
