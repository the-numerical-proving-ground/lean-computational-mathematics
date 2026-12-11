import ComputationalMathematics.Geometry.Manifold.MetricChartDensity
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.Determinant

/-!
# Actual chart-density change of variables

The actual chart transition has its actual Frechet derivative.
Its determinant is the determinant of the actual coordinate matrix from the
proved chart-frame theorem. Applying the pinned Jacobian theorem yields a
weighted integral identity on the actual overlap, with the density of the
supplied genuine smooth Riemannian metric. No Jacobian/density/volume profile
is supplied. This is an overlap measure compatibility prerequisite, not yet
a global volume construction. No norms or global instances are changed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
namespace NumStability.Geometry.Manifold.ChartDensityChangeOfVariables

open ChartGramTransition MetricChartDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The actual overlap map from b-coordinates to a-coordinates. -/
def overlapTransition (a b : M) : OpenPartialHomeomorph E E :=
  (chartAt E b).symm.trans (chartAt E a)

omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- The determinant of the actual transition coordinate matrix is the actual
basis-independent determinant required by the Jacobian theorem. -/
theorem chartTransitionMatrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ E) (a b p : M) :
    (chartTransitionMatrix e a b p).det = (chartTransitionDerivative (E := E) a b p).det := by
  have h : chartTransitionMatrix e a b p =
      LinearMap.toMatrix e e (chartTransitionDerivative (E := E) a b p).toLinearMap := by
    ext i j
    simp only [chartTransitionMatrix, LinearMap.toMatrix_apply]
    rfl
  rw [h]
  exact LinearMap.det_toMatrix e _

/-- Genuine differentiability of the actual overlap, with the same actual
transition derivative as the chart-frame and density theorems. -/
theorem overlapTransition_hasFDerivAt (a b : M) (y : E)
    (hy : y ∈ (overlapTransition (E := E) a b).source) :
    HasFDerivAt (overlapTransition (E := E) a b)
      (chartTransitionDerivative (E := E) a b ((chartAt E b).symm y)) y := by
  have hyb : y ∈ (chartAt E b).target := hy.1
  have hpa : (chartAt E b).symm y ∈ (chartAt E a).source := hy.2
  have ha : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a)
      ((chartAt E b).symm y) :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) (chart_mem_atlas E a) hpa
  have hb : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E b).symm y :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E b) hyb
  have hcomp : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E))
      ((chartAt E a) ∘ (chartAt E b).symm) y :=
    ha.comp (E := E) (E' := E) (E'' := E)
      (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y hb
  have hd : chartTransitionDerivative (E := E) a b ((chartAt E b).symm y) =
      fderiv ℝ ((chartAt E a) ∘ (chartAt E b).symm) y := by
    dsimp only [chartTransitionDerivative]
    rw [(chartAt E b).right_inv hyb, mfderiv_eq_fderiv]
    rfl
  rw [hd]
  exact hcomp.differentiableAt.hasFDerivAt

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual metric density read at the actual inverse-chart point. -/
def coordinateDensity (e : Module.Basis ι ℝ E) (a : M) (y : E) : ℝ :=
  metricChartDensity g e a ((chartAt E a).symm y)

/-- Actual density covariance on the actual coordinate overlap, with the
basis-independent actual derivative determinant. -/
theorem coordinateDensity_transition (e : Module.Basis ι ℝ E) (a b : M) (y : E)
    (hy : y ∈ (overlapTransition (E := E) a b).source) :
    coordinateDensity g e b y =
      |(chartTransitionDerivative (E := E) a b ((chartAt E b).symm y)).det| *
        coordinateDensity g e a (overlapTransition (E := E) a b y) := by
  have hyb : y ∈ (chartAt E b).target := hy.1
  have hpa : (chartAt E b).symm y ∈ (chartAt E a).source := hy.2
  have hpb : (chartAt E b).symm y ∈ (chartAt E b).source :=
    (chartAt E b).map_target hyb
  have h := metricChartDensity_transition g e a b ((chartAt E b).symm y) hpa hpb
  rw [chartTransitionMatrix_det] at h
  have hi : (chartAt E a).symm (overlapTransition (E := E) a b y) =
      (chartAt E b).symm y := (chartAt E a).left_inv hpa
  simpa only [coordinateDensity, hi] using h

/-- Weighted change of variables for the actual metric density on the actual
overlap. Quantification over arbitrary nonnegative functions is enough to
identify the corresponding local measures; no global volume is assumed. -/
theorem weighted_lintegral_transition [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (e : Module.Basis ι ℝ E) (a b : M) (φ : E → ℝ≥0∞) :
    (∫⁻ z in (overlapTransition (E := E) a b).target,
      φ z * ENNReal.ofReal (coordinateDensity g e a z) ∂e.addHaar) =
    ∫⁻ y in (overlapTransition (E := E) a b).source,
      φ (overlapTransition (E := E) a b y) * ENNReal.ofReal (coordinateDensity g e b y)
        ∂e.addHaar := by
  let T := overlapTransition (E := E) a b
  have hJ := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul e.addHaar
    T.open_source.measurableSet
    (fun y hy => (overlapTransition_hasFDerivAt a b y hy).hasFDerivWithinAt)
    T.injOn (fun z => φ z * ENNReal.ofReal (coordinateDensity g e a z))
  have htarget : T '' T.source = T.target :=
    PartialEquiv.image_source_eq_target T.toPartialEquiv
  rw [htarget] at hJ
  rw [hJ]
  apply setLIntegral_congr_fun T.open_source.measurableSet
  intro y hy
  dsimp only
  rw [coordinateDensity_transition g e a b y hy, ENNReal.ofReal_mul (abs_nonneg _)]
  ac_rfl

end NumStability.Geometry.Manifold.ChartDensityChangeOfVariables
