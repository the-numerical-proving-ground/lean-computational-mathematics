import ComputationalMathematics.Analysis.Geometry.StereographicCoordinateCoefficient

/-!
# Derivative of the actual stereographic connection coefficient

The coordinate space retains its original Pi norm. The literal linear part
of the already-proved actual coefficient is bundled, then the genuine product
rule differentiates that coefficient at zero. No connection or jet datum is
supplied as an input.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators
namespace NumStability.Analysis.Geometry.StereographicCoefficientDerivative
open CoordinateMetricDerivative StereographicConformalMatrix StereographicCoordinateCoefficient

variable {ι : Type*} [Fintype ι]

/-- The continuous linear functional `z ↦ z ⬝ᵥ v`. -/
def dotReadout (v : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, v i • ContinuousLinearMap.proj i

theorem dotReadout_apply (v z : ι → ℝ) : dotReadout v z = z ⬝ᵥ v := by
  simp only [dotReadout, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- The continuous linear map `z ↦ (z ⬝ᵥ u) • v + (z ⬝ᵥ v) • u - (u ⬝ᵥ v) • z`. -/
def coefficientLinearPart (u v : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (dotReadout u).smulRight v + (dotReadout v).smulRight u -
    (u ⬝ᵥ v) • ContinuousLinearMap.id ℝ (ι → ℝ)

theorem coefficientLinearPart_apply (u v z : ι → ℝ) :
    coefficientLinearPart u v z = (z ⬝ᵥ u) • v + (z ⬝ᵥ v) • u - (u ⬝ᵥ v) • z := by
  simp only [coefficientLinearPart, add_apply,
    sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply, dotReadout_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar weight `-2 / (‖A z‖ ^ 2 + 4)`. -/
def weight (A : (ι → ℝ) →L[ℝ] E) (z : ι → ℝ) : ℝ := -2 / (‖A z‖ ^ 2 + 4)

omit [Fintype ι] in
theorem weight_zero (A : (ι → ℝ) →L[ℝ] E) : weight A 0 = -1 / 2 := by
  norm_num [weight]

theorem contDiff_weight (A : (ι → ℝ) →L[ℝ] E) : ContDiff ℝ ∞ (weight A) := by
  exact contDiff_const.div (((contDiff_norm_sq ℝ).comp A.contDiff).add contDiff_const)
    (fun z => ne_of_gt (by positivity : 0 < ‖A z‖ ^ 2 + 4))

variable [DecidableEq ι]

theorem coefficient_eq_weight_linearPart (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v) (u v z : ι → ℝ) :
    coordinateCoefficient (matrixMetric A) z u v = weight A z • coefficientLinearPart u v z := by
  rw [coordinateCoefficient_formula A hA, coefficientLinearPart_apply]
  rfl

theorem contDiff_coefficient (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v) (u v : ι → ℝ) :
    ContDiff ℝ ∞ (fun z => coordinateCoefficient (matrixMetric A) z u v) := by
  have heq : (fun z => coordinateCoefficient (matrixMetric A) z u v) =
      (fun z => weight A z • coefficientLinearPart u v z) :=
    funext (fun z => coefficient_eq_weight_linearPart A hA u v z)
  rw [heq]
  exact (contDiff_weight A).smul (coefficientLinearPart u v).contDiff

/-- The actual first derivative of the actual metric-derived coefficient. -/
theorem hasFDerivAt_coefficient_zero (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v) (u v : ι → ℝ) :
    HasFDerivAt (fun z => coordinateCoefficient (matrixMetric A) z u v)
      ((-1 / 2 : ℝ) • coefficientLinearPart u v) (0 : ι → ℝ) := by
  have heq : (fun z => coordinateCoefficient (matrixMetric A) z u v) =
      (fun z => weight A z • coefficientLinearPart u v z) :=
    funext (fun z => coefficient_eq_weight_linearPart A hA u v z)
  rw [heq]
  let B := coefficientLinearPart u v
  have hc := (contDiff_weight A).differentiable (by simp) (0 : ι → ℝ)
  have hb := B.hasFDerivAt (x := (0 : ι → ℝ))
  have hp := hc.hasFDerivAt.smul hb
  have hD : weight A 0 • B + (fderiv ℝ (weight A) 0).smulRight (B 0) = (-1 / 2 : ℝ) • B := by
    ext w i
    change weight A 0 * B w i + (fderiv ℝ (weight A) 0 w) * B 0 i = (-1 / 2 : ℝ) * B w i
    rw [weight_zero, map_zero]
    simp
  rw [hD] at hp
  exact hp

theorem fderiv_coefficient_zero_apply (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ u v : ι → ℝ, inner ℝ (A u) (A v) = u ⬝ᵥ v) (u v w : ι → ℝ) :
    fderiv ℝ (fun z => coordinateCoefficient (matrixMetric A) z u v) (0 : ι → ℝ) w =
      (-1 / 2 : ℝ) • ((w ⬝ᵥ u) • v + (w ⬝ᵥ v) • u - (u ⬝ᵥ v) • w) := by
  rw [(hasFDerivAt_coefficient_zero A hA u v).fderiv]
  change (-1 / 2 : ℝ) • coefficientLinearPart u v w = _
  rw [coefficientLinearPart_apply]

end NumStability.Analysis.Geometry.StereographicCoefficientDerivative
