import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentKernel
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusInducedMetric
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusMultiplication

/-!
# Actual Frobenius tangent isometries

The canonical left readout is measured against
the actual induced Riemannian metric, not the norm of arbitrary chart
coordinates. Its value is obtained from the actual matrix inclusion derivative.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold Bundle
namespace NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusTangentIsometry
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  FrobeniusInducedMetric

/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real `n × n` matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
/-- The Frobenius inner product on real skew-symmetric `n × n` matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  FrobeniusInnerProduct.skewInnerProductSpace n
/-- The chosen smooth atlas on the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n

local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

theorem orthogonalReadout_inner {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (v w : Skew n) :
    inner ℝ (orthogonalLeftReadout A v) (orthogonalLeftReadout A w) =
      (orthogonalMetric n).inner A v w := by
  change @inner ℝ (Mat n) _ ((orthogonalLeftReadout A v).val)
      ((orthogonalLeftReadout A w).val) =
    @inner ℝ (Mat n) _ (orthogonalDerivative A v) (orthogonalDerivative A w)
  rw [orthogonalLeftReadout_val, orthogonalLeftReadout_val]
  apply FrobeniusMultiplication.inner_mul_left
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
  simpa only [Matrix.transpose_transpose] using
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property

theorem specialReadout_inner {n : ℕ} (A : Frobenius.SpecialOrthogonal n)
    (v w : Skew n) :
    inner ℝ (specialLeftReadout A v) (specialLeftReadout A w) =
      (specialMetric n).inner A v w := by
  change @inner ℝ (Mat n) _ ((specialLeftReadout A v).val)
      ((specialLeftReadout A w).val) =
    @inner ℝ (Mat n) _ (specialDerivative A v) (specialDerivative A w)
  rw [specialLeftReadout_val, specialLeftReadout_val]
  apply FrobeniusMultiplication.inner_mul_left
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
  simpa only [Matrix.transpose_transpose] using!
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (Frobenius.toO n A).property

/-- The actual induced tangent metric is transported to the fixed skew model. -/
def orthogonalTangentIsometry {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ, Skew n)) A ≃ₗᵢ[ℝ] Skew n := by
  letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  let e : TangentSpace (𝓘(ℝ, Skew n)) A ≃ₗ[ℝ] Skew n :=
    (orthogonalLeftReadout A).toLinearEquiv
  apply e.isometryOfInner
  intro v w
  exact orthogonalReadout_inner A v w

/-- The same isometry uses the existing SO carrier and its actual metric. -/
def specialTangentIsometry {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ, Skew n)) A ≃ₗᵢ[ℝ] Skew n := by
  letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  let e : TangentSpace (𝓘(ℝ, Skew n)) A ≃ₗ[ℝ] Skew n :=
    (specialLeftReadout A).toLinearEquiv
  apply e.isometryOfInner
  intro v w
  exact specialReadout_inner A v w

end NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusTangentIsometry
