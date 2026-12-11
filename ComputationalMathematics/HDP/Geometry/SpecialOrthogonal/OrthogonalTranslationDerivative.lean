import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothGroup
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentKernel
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusMultiplication
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Actual inclusion derivatives of orthogonal translations

The actual chosen O and SO atlases and
their existing group operations are retained. The chain rule is applied to
globally identical matrix-valued composites. The last two identities concern
Mathlib's existing `mulInvariantVectorField`, with its actual tangent at one.
No selected-coordinate derivative or tangent norm is stipulated.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold

namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalTranslationDerivative

open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothInclusion OrthogonalSmoothGroup FrobeniusMultiplication

/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra

section Generic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Skew n) M]

/-- Differentiate an actual global matrix intertwining identity. The matrix
map is a continuous linear map; the tangent inputs use the underlying model. -/
theorem actualDerivative_intertwines
    (j : M → Mat n)
    (hj : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ j)
    (g : M → M)
    (hg : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) ∞ g)
    (T : Mat n →L[ℝ] Mat n)
    (heq : j ∘ g = (T : Mat n → Mat n) ∘ j) (B : M) (v : Skew n) :
    actualDerivative j (g B)
        (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) g B v) =
      T (actualDerivative j B v) := by
  have hjB := (hj B).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hjgB := (hj (g B)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hgB := (hg B).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hT : HasMFDerivAt (𝓘(ℝ, Mat n)) (𝓘(ℝ, Mat n))
      (T : Mat n → Mat n) (j B) T := T.hasFDerivAt.hasMFDerivAt
  have hcomp := (hT.comp B hjB.hasMFDerivAt).mfderiv
  calc
    actualDerivative j (g B)
        (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) g B v) =
        mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (j ∘ g) B v :=
      (mfderiv_comp_apply B hjgB hgB v).symm
    _ = mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
        ((T : Mat n → Mat n) ∘ j) B v := by rw [heq]
    _ = T (actualDerivative j B v) := by rw [hcomp]; rfl

end Generic

/-- The charted-space structure on the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  orthogonalLieGroup n
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  specialLieGroup n

/-- Actual left translation on O, read through its actual matrix inclusion. -/
theorem orthogonalDerivative_mul_left {n : ℕ}
    (A B : Matrix.orthogonalGroup (Fin n) ℝ) (v : Skew n) :
    orthogonalDerivative (A * B)
        (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) (A * ·) B v) =
      (A : Mat n) * orthogonalDerivative B v := by
  exact actualDerivative_intertwines
    (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n)
    (contMDiff_orthogonal_val n) (A * ·) contMDiff_mul_left
    (mulLeftLinearIsometry (A : Mat n) A.property).toContinuousLinearMap
    (by funext C; rfl) B v

/-- Actual right translation on O, read through its actual matrix inclusion. -/
theorem orthogonalDerivative_mul_right {n : ℕ}
    (A B : Matrix.orthogonalGroup (Fin n) ℝ) (v : Skew n) :
    orthogonalDerivative (B * A)
        (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) (· * A) B v) =
      orthogonalDerivative B v * (A : Mat n) := by
  exact actualDerivative_intertwines
    (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n)
    (contMDiff_orthogonal_val n) (· * A) contMDiff_mul_right
    (mulRightLinearIsometry (A : Mat n) A.property).toContinuousLinearMap
    (by funext C; rfl) B v

/-- Actual left translation on SO, using the same chosen transported atlas. -/
theorem specialDerivative_mul_left {n : ℕ}
    (A B : Frobenius.SpecialOrthogonal n) (v : Skew n) :
    specialDerivative (A * B)
        (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) (A * ·) B v) =
      (A : Mat n) * specialDerivative B v := by
  exact actualDerivative_intertwines
    (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n)
    (contMDiff_special_val n) (A * ·) contMDiff_mul_left
    (mulLeftLinearIsometry (A : Mat n) (Frobenius.toO n A).property).toContinuousLinearMap
    (by funext C; rfl) B v

/-- Actual right translation on SO, using the same chosen transported atlas. -/
theorem specialDerivative_mul_right {n : ℕ}
    (A B : Frobenius.SpecialOrthogonal n) (v : Skew n) :
    specialDerivative (B * A)
        (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) (· * A) B v) =
      specialDerivative B v * (A : Mat n) := by
  exact actualDerivative_intertwines
    (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n)
    (contMDiff_special_val n) (· * A) contMDiff_mul_right
    (mulRightLinearIsometry (A : Mat n) (Frobenius.toO n A).property).toContinuousLinearMap
    (by funext C; rfl) B v

/-- Mathlib's existing invariant field has the expected actual inclusion image
on O. Its input is the built-in tangent space at the actual group identity. -/
theorem orthogonalDerivative_mulInvariantVectorField {n : ℕ}
    (v : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalDerivative A (mulInvariantVectorField v A) =
      (A : Mat n) * orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) v := by
  simpa only [mul_one, mulInvariantVectorField] using
    orthogonalDerivative_mul_left A (1 : Matrix.orthogonalGroup (Fin n) ℝ) v

/-- Mathlib's existing invariant field has the expected actual inclusion image
on SO. No independent replacement field is introduced. -/
theorem specialDerivative_mulInvariantVectorField {n : ℕ}
    (v : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
    (A : Frobenius.SpecialOrthogonal n) :
    specialDerivative A (mulInvariantVectorField v A) =
      (A : Mat n) * specialDerivative (1 : Frobenius.SpecialOrthogonal n) v := by
  simpa only [mul_one, mulInvariantVectorField] using
    specialDerivative_mul_left A (1 : Frobenius.SpecialOrthogonal n) v

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalTranslationDerivative
