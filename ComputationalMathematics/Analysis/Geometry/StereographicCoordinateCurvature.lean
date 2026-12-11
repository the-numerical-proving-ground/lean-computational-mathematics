import ComputationalMathematics.Analysis.Geometry.StereographicCoefficientDerivative
import ComputationalMathematics.Analysis.Geometry.CoordinateRicciContraction

/-!
# Actual stereographic curvature at the centered coordinate origin

The existing coordinate covariant derivative and curvature definitions are
evaluated directly. The actual derivative of the actual coefficient supplies
the commutator terms; no curvature formula is a premise or a definition.
The original coordinate Pi and elementwise matrix norms are retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators
namespace NumStability.Analysis.Geometry.StereographicCoordinateCurvature
open CoordinateMetricDerivative CoordinateCovariantDerivative CoordinateCurvature CoordinateRicciContraction
open StereographicConformalMatrix StereographicCoordinateCoefficient StereographicCoefficientDerivative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual covariant differentiation of constant coordinate fields. -/
theorem covariantDerivative_constant_fields (G : (ι → ℝ) → Matrix ι ι ℝ) (u v : ι → ℝ) :
    covariantDerivative G (fun _ => u) (fun _ => v) =
      (fun z => coordinateCoefficient G z u v) := by
  funext z
  simp only [covariantDerivative, fderiv_const_apply, zero_apply, zero_add]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the actual centered point, the actual coefficient vanishes for every
pair of actual field values, so the derivative term is the whole connection. -/
theorem covariantDerivative_origin (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v)
    (U W : (ι → ℝ) → (ι → ℝ)) :
    covariantDerivative (matrixMetric A) U W (0 : ι → ℝ) =
      fderiv ℝ W (0 : ι → ℝ) (U 0) := by
  simp only [covariantDerivative, coordinateCoefficient_zero A hA, add_zero]

/-- The actual connection curvature, with the sphere-positive convention,
computed from its genuine commutator on constant fields at the origin. -/
theorem coordinateCurvature_origin (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v)
    (u v w : ι → ℝ) :
    coordinateCurvature (matrixMetric A) (fun _ => u) (fun _ => v) (fun _ => w)
      (0 : ι → ℝ) = (v ⬝ᵥ w) • u - (u ⬝ᵥ w) • v := by
  rw [coordinateCurvature, covariantDerivative_origin A hA,
    covariantDerivative_origin A hA, covariantDerivative_origin A hA]
  simp only [fderiv_const_apply, zero_apply, sub_zero]
  rw [covariantDerivative_constant_fields, covariantDerivative_constant_fields,
    fderiv_coefficient_zero_apply A hA, fderiv_coefficient_zero_apply A hA]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [dotProduct_comm v u]
  ring

/-- The genuine Ricci trace of the actual coefficient's actual curvature,
on any original open coordinate domain containing the origin. Smoothness
and positivity are derived from the literal metric, not supplied profiles. -/
theorem coordinateRicci_origin (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v)
    (S : Set (ι → ℝ)) (hS : IsOpen S) (h0 : (0 : ι → ℝ) ∈ S) (v w : ι → ℝ) :
    coordinateRicci (matrixMetric A) S hS (contDiff_matrixMetric A).contDiffOn
      (fun z _ => matrixMetric_posDef A z) 0 h0 v w =
      ((Fintype.card ι : ℝ) - 1) * (v ⬝ᵥ w) := by
  rw [coordinateRicci_eq_sum]
  simp_rw [coordinateCurvature_origin A hA]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    single_dotProduct, one_mul, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ((Fintype.card ι : ℝ) * (v ⬝ᵥ w)) - (w ⬝ᵥ v) = _
  rw [dotProduct_comm w v]
  ring

end NumStability.Analysis.Geometry.StereographicCoordinateCurvature
