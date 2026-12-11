import ComputationalMathematics.Analysis.Geometry.StereographicConformalMatrix

/-!
# The actual stereographic Koszul coefficient

The coefficient is evaluated using the genuine metric derivative and the
proved Koszul identity. Orthogonality is a mathematical hypothesis on a fixed
coordinate map; a sphere application must derive it from its actual basis.
The original coordinate Pi norm is retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators
namespace NumStability.Analysis.Geometry.StereographicCoordinateCoefficient
open CoordinateKoszul CoordinateMetricDerivative
open StereographicConformalFactor StereographicConformalPullback StereographicConformalMatrix

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- The literal trilinear derivative of the actual scalar metric matrix. -/
theorem metricDerivative_formula (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v)
    (z u v w : ι → ℝ) :
    metricDerivative (matrixMetric A) z u v w =
      slope (A z) * (z ⬝ᵥ u) * (v ⬝ᵥ w) := by
  rw [metricDerivative_apply, fderiv_matrixMetric]
  change v ⬝ᵥ ((pulledDerivative A z u • (1 : Matrix ι ι ℝ)) *ᵥ w) = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  change (slope (A z) * inner ℝ (A z) (A u)) * (v ⬝ᵥ w) = _
  rw [hA]

/-- Exact actual coordinate coefficient, derived from the existing Koszul
identity; it is not a replacement definition of the connection. -/
theorem coordinateCoefficient_formula (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v)
    (z u v : ι → ℝ) :
    coordinateCoefficient (matrixMetric A) z u v =
      (-2 / (‖A z‖ ^ 2 + 4) : ℝ) •
        ((z ⬝ᵥ u) • v + (z ⬝ᵥ v) • u - (u ⬝ᵥ v) • z) := by
  ext i
  have hk := coordinateCoefficient_koszul (matrixMetric A) z
    (matrixMetric_posDef A z) u v (Pi.single i 1)
  rw [metricDerivative_formula A hA, metricDerivative_formula A hA,
    metricDerivative_formula A hA] at hk
  simp only [matrixMetric, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one] at hk
  have hq : 0 < pulledFactor A z := factor_pos (A z)
  have hd : ‖A z‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hs : slope (A z) =
      (2 * pulledFactor A z) * (-2 / (‖A z‖ ^ 2 + 4)) := by
    unfold StereographicConformalFactor.slope pulledFactor factor
    field_simp [hd]
    ring
  change coordinateCoefficient (matrixMetric A) z u v i =
    (-2 / (‖A z‖ ^ 2 + 4)) *
      ((z ⬝ᵥ u) * v i + (z ⬝ᵥ v) * u i - (u ⬝ᵥ v) * z i)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hq.ne')
  calc
    (2 * pulledFactor A z) * coordinateCoefficient (matrixMetric A) z u v i =
        slope (A z) * ((z ⬝ᵥ u) * v i + (z ⬝ᵥ v) * u i - (u ⬝ᵥ v) * z i) := by
      nlinarith only [hk]
    _ = (2 * pulledFactor A z) *
        ((-2 / (‖A z‖ ^ 2 + 4)) *
          ((z ⬝ᵥ u) * v i + (z ⬝ᵥ v) * u i - (u ⬝ᵥ v) * z i)) := by
      rw [hs]
      ring

theorem coordinateCoefficient_zero (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v)
    (u v : ι → ℝ) : coordinateCoefficient (matrixMetric A) 0 u v = 0 := by
  rw [coordinateCoefficient_formula A hA]
  simp

end NumStability.Analysis.Geometry.StereographicCoordinateCoefficient
