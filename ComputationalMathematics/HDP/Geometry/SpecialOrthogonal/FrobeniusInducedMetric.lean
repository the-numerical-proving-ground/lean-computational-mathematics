import ComputationalMathematics.Analysis.Geometry.ImmersionMetric
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusInnerProduct
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothInclusion

/-!
# Smooth induced Frobenius metrics on the actual orthogonal groups

The smooth Frobenius metric on the actual
orthogonal and special orthogonal carriers is induced by their actual smooth
matrix inclusions. Literal entry-sum and trace formulas retain the unnormalized
Frobenius convention. The chosen atlases are explicit, and no new tangent norm
or global instance is installed. No path-distance or curvature claim is made.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusInducedMetric
open OrthogonalLinearization OrthogonalFixedSkew
open NumStability.Analysis.Geometry

/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real `n × n` matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional
/-- The chosen smooth atlas on the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The actual smooth metric induced on O(n) by its matrix inclusion. -/
def orthogonalMetric (n : ℕ) :
    letI := OrthogonalSmoothAtlas.chosenChartedSpace n
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, Skew n)) ∞ (Skew n)
      (fun A : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) A) :=
  ImmersionMetric.inducedMetric
    (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n)
    (OrthogonalSmoothInclusion.contMDiff_orthogonal_val n)
    OrthogonalSmoothInclusion.orthogonal_mfderiv_val_injective

theorem orthogonalMetric_inner_eq_entry_sum {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    let D := (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) A : Skew n →L[ℝ] Mat n)
    (orthogonalMetric n).inner A v w = ∑ i, ∑ j, D v i j * D w i j := by
  change @inner ℝ (Mat n) _
    ((mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) A : Skew n →L[ℝ] Mat n) v)
    ((mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) A : Skew n →L[ℝ] Mat n) w) = _
  exact FrobeniusInnerProduct.inner_matrix_eq_entry_sum _ _

theorem orthogonalMetric_inner_eq_trace {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    let D := (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) A : Skew n →L[ℝ] Mat n)
    let X : Mat n := D v
    let Y : Mat n := D w
    (orthogonalMetric n).inner A v w = Matrix.trace (X.transpose * Y) := by
  change @inner ℝ (Mat n) _
    ((mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) A : Skew n →L[ℝ] Mat n) v)
    ((mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) A : Skew n →L[ℝ] Mat n) w) = _
  exact FrobeniusInnerProduct.inner_matrix_eq_trace _ _

/-- The actual smooth metric induced on the existing SO(n) carrier. -/
def specialMetric (n : ℕ) :
    letI := SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, Skew n)) ∞ (Skew n)
      (fun A : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) A) :=
  ImmersionMetric.inducedMetric
    (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n)
    (OrthogonalSmoothInclusion.contMDiff_special_val n)
    OrthogonalSmoothInclusion.special_mfderiv_val_injective

theorem specialMetric_inner_eq_entry_sum {n : ℕ}
    (A : Frobenius.SpecialOrthogonal n) (v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    let D := (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) A : Skew n →L[ℝ] Mat n)
    (specialMetric n).inner A v w = ∑ i, ∑ j, D v i j * D w i j := by
  change @inner ℝ (Mat n) _
    ((mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) A : Skew n →L[ℝ] Mat n) v)
    ((mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) A : Skew n →L[ℝ] Mat n) w) = _
  exact FrobeniusInnerProduct.inner_matrix_eq_entry_sum _ _

theorem specialMetric_inner_eq_trace {n : ℕ}
    (A : Frobenius.SpecialOrthogonal n) (v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    let D := (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) A : Skew n →L[ℝ] Mat n)
    let X : Mat n := D v
    let Y : Mat n := D w
    (specialMetric n).inner A v w = Matrix.trace (X.transpose * Y) := by
  change @inner ℝ (Mat n) _
    ((mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) A : Skew n →L[ℝ] Mat n) v)
    ((mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) A : Skew n →L[ℝ] Mat n) w) = _
  exact FrobeniusInnerProduct.inner_matrix_eq_trace _ _

end NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusInducedMetric
