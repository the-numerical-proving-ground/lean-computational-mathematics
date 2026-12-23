/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.MetricSpace.Defs

/-!
# Euclidean matrix operator-norm coherence and normal functional calculus

The selected norm is Mathlib's actual
L2 operator norm; its selected metric retains the original product uniformity
and topology. The operator acts on the original Euclidean vectors by matrix
multiplication. These statements impose no nonempty-index assumption.

-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped Matrix

section L2OperatorConstruction
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜]

section ProductStructures

variable [Fintype m] [Fintype n] [DecidableEq n]

/-- The metric selected for the Euclidean matrix operator norm has exactly
the ordinary product uniform structure on the original matrix carrier. -/
theorem l2OpMetricSpace_uniformSpace :
    (Matrix.instL2OpMetricSpace (𝕜 := 𝕜) (m := m) (n := n)).toPseudoMetricSpace.toUniformSpace =
      Matrix.instUniformSpace m n 𝕜 := by
  rfl

/-- The topology underlying that same metric is exactly the topology of
the ordinary product uniform structure, with no change of matrix carrier. -/
theorem l2OpMetricSpace_topologicalSpace :
    ((Matrix.instL2OpMetricSpace (𝕜 := 𝕜) (m := m) (n := n)).toPseudoMetricSpace.toUniformSpace).toTopologicalSpace =
      (Matrix.instUniformSpace m n 𝕜).toTopologicalSpace := by
  exact congrArg (fun U : UniformSpace (Matrix m n 𝕜) => U.toTopologicalSpace)
    (l2OpMetricSpace_uniformSpace (𝕜 := 𝕜) (m := m) (n := n))

end ProductStructures

section SquareMatrices

variable [Fintype n] [DecidableEq n]

/-- The L2 operator-normed ring retains the ordinary matrix ring operations. -/
theorem l2OpNormedRing_ring :
    (Matrix.instL2OpNormedRing (𝕜 := 𝕜) (n := n)).toRing =
      (Matrix.instRing : Ring (Matrix n n 𝕜)) := by
  rfl

/-- The L2 operator-normed algebra retains the ordinary scalar matrix algebra. -/
theorem l2OpNormedAlgebra_algebra :
    (Matrix.instL2OpNormedAlgebra (𝕜 := 𝕜) (n := n)).toAlgebra =
      (Matrix.instAlgebra : Algebra 𝕜 (Matrix n n 𝕜)) := by
  rfl

/-- The operator used to define the L2 matrix norm applies the original
matrix to the underlying coordinate vector, then returns to Euclidean space. -/
theorem toEuclideanCLM_apply_eq_mulVec (M : Matrix n n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := by
  simpa only [WithLp.toLp_ofLp] using
    (Matrix.toEuclideanCLM_toLp M (WithLp.ofLp x))

/-- Exact induced Euclidean operator-norm characterization, including empty
index types. The hypothesis c≥0 is the ordinary norm-bound characterization
condition, not a condition on the matrix or on its dimension. -/
theorem l2OpNorm_le_iff_mulVec (M : Matrix n n 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    ‖M‖ ≤ c ↔
      ∀ x : EuclideanSpace 𝕜 n,
        ‖WithLp.toLp 2 (M *ᵥ WithLp.ofLp x)‖ ≤ c * ‖x‖ := by
  rw [Matrix.cstar_norm_def]
  simpa only [toEuclideanCLM_apply_eq_mulVec] using
    (ContinuousLinearMap.opNorm_le_iff (f := Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M) hc)

end SquareMatrices

end Matrix

namespace Matrix

/-- The canonical complex matrix C⋆-algebra using the actual Euclidean
operator norm, ordinary matrix star/algebra, and product uniformity. -/
@[instance_reducible] def l2OpCStarAlgebra (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CStarAlgebra (Matrix ι ι ℂ) where
  toNormedRing := Matrix.instL2OpNormedRing
  toStarRing := Matrix.instStarRing
  toCompleteSpace := inferInstance
  toCStarRing := Matrix.instCStarRing
  toNormedAlgebra := Matrix.instL2OpNormedAlgebra
  toStarModule := inferInstance

end Matrix
end L2OperatorConstruction

namespace Matrix

/-- Normal functional calculus exists under the ordinary matrix ring, star,
algebra and product topology. The operator norm is used only in this proof. -/
theorem normalContinuousFunctionalCalculus (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousFunctionalCalculus ℂ (Matrix ι ι ℂ) IsStarNormal := by
  let : CStarAlgebra (Matrix ι ι ℂ) := l2OpCStarAlgebra ι
  exact IsStarNormal.instContinuousFunctionalCalculus

/-- The actual complex normal functional calculus on finite matrices with
the canonical Euclidean operator-norm C⋆-algebra. Its input remains an
arbitrary total complex function; normality/continuity are not extra inputs.
The underlying library calculus retains its totalized exceptional branches. -/
def normalCFC {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℂ → ℂ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  letI : ContinuousFunctionalCalculus ℂ (Matrix ι ι ℂ) IsStarNormal :=
    normalContinuousFunctionalCalculus ι
  cfc (p := IsStarNormal) f M

/-- Pointwise identification with the original library operation under the
exact named structure and normal-CFC predicate dictionaries. -/
theorem normalCFC_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℂ → ℂ) (M : Matrix ι ι ℂ) :
    normalCFC f M =
      (letI : CStarAlgebra (Matrix ι ι ℂ) := l2OpCStarAlgebra ι
       letI : ContinuousFunctionalCalculus ℂ (Matrix ι ι ℂ) IsStarNormal :=
         IsStarNormal.instContinuousFunctionalCalculus
       cfc (p := IsStarNormal) f M) := by
  rfl

end Matrix
