import ComputationalMathematics.Geometry.Manifold.RiemannianLipschitzCurveEnergy
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Genuine compactly supported coordinate variations and pointwise first variation

The literal family Q+epsilon*phi is globally Lipschitz when
Q is globally Lipschitz and phi is genuinely smooth with compact support.
Support contained in the open time interval fixes its actual endpoints.
Actual joint continuity and compactness of the closed time interval derive
uniform small-parameter confinement in an actual open coordinate ball.
Actual scalar metric-entry derivatives give the pointwise Gateaux derivative
of literal coordinate kinetic energy. A genuine actual inverse-chart germ
binds that coordinate integrand to the actual supplied-g manifold velocity
energy wherever Q has its actual time derivative. No variation/first-variation
or Euler--Lagrange profile is supplied or inferred. The dominated integral
derivative and weak EL remain separate next obligations. All finite bases,
including empty, and original model/atlas/norms are retained.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianCoordinateVariations

open BasisChartCoordinates BasisChartDifferentialTransport ChartDistanceLowerBound
open RiemannianLipschitzCurveEnergy RiemannianMetricCurveSlope

variable {ι : Type*} [Fintype ι]

/-- The literal compact-variation family in the original finite coordinates. -/
def variation (Q φ : ℝ → (ι → ℝ)) (ε t : ℝ) : ι → ℝ := Q t + ε • φ t

/-- True smooth compact support produces genuine globally Lipschitz members
of the literal variation family; no Lipschitz profile is assumed for phi. -/
theorem variation_lipschitz (Q φ : ℝ → (ι → ℝ)) (K : ℝ≥0)
    (hQ : LipschitzWith K Q) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (ε : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (variation Q φ ε) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  let A : (ι → ℝ) →L[ℝ] (ι → ℝ) := ε • ContinuousLinearMap.id ℝ (ι → ℝ)
  refine ⟨K + ‖A‖₊ * C, ?_⟩
  have hs := hQ.add (A.lipschitzWith.comp hC)
  simpa only [variation, A, Function.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply] using! hs

omit [Fintype ι] in
/-- Actual support containment fixes the actual two endpoint values. -/
theorem variation_endpoints (Q φ : ℝ → (ι → ℝ)) (l r ε : ℝ)
    (hφ : tsupport φ ⊆ Ioo l r) : variation Q φ ε l = Q l ∧ variation Q φ ε r = Q r := by
  have hl : l ∉ tsupport φ := fun h => (lt_irrefl l) (hφ h).1
  have hr : r ∉ tsupport φ := fun h => (lt_irrefl r) (hφ h).2
  simp only [variation, image_eq_zero_of_notMem_tsupport hl,
    image_eq_zero_of_notMem_tsupport hr, smul_zero, add_zero, and_self]

/-- True joint continuity and compact time give uniform small-parameter
confinement of the literal variation in the actual coordinate ball. -/
theorem exists_variation_ball_radius (Q φ : ℝ → (ι → ℝ))
    (hQ : Continuous Q) (hφ : Continuous φ) (x : ι → ℝ) (δ l r : ℝ)
    (hmem : MapsTo Q (Icc l r) (Metric.ball x δ)) :
    ∃ η > (0 : ℝ), ∀ ε : ℝ, |ε| < η →
      MapsTo (variation Q φ ε) (Icc l r) (Metric.ball x δ) := by
  have hc : Continuous (fun z : ℝ × ℝ => variation Q φ z.1 z.2) :=
    (hQ.comp continuous_snd).add (continuous_fst.smul (hφ.comp continuous_snd))
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc l r, variation Q φ ε t ∈ Metric.ball x δ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hzero : variation Q φ 0 t ∈ Metric.ball x δ := by
      simpa only [variation, zero_smul, add_zero] using hmem ht
    exact hc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hzero)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨η, hη, fun ε hε t ht => ?_⟩
  have hεball : ε ∈ Metric.ball (0 : ℝ) η := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hε
  exact hball hεball t ht

/-- Actual time derivatives of the genuine variation, with no smoothness
assumption on Q beyond its actual derivative at this point. -/
theorem variation_hasDerivAt_time (Q φ : ℝ → (ι → ℝ)) (ε t : ℝ)
    (hQ : DifferentiableAt ℝ Q t) (hφ : DifferentiableAt ℝ φ t) :
    HasDerivAt (variation Q φ ε) (deriv Q t + ε • deriv φ t) t :=
  hQ.hasDerivAt.add (hφ.hasDerivAt.const_smul ε)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- Literal coordinate kinetic energy of the actual time-variation velocity. -/
def variationEnergyIntegrand (e : Module.Basis ι ℝ E) (a : M)
    (Q φ : ℝ → (ι → ℝ)) (ε t : ℝ) : ℝ :=
  (deriv Q t + ε • deriv φ t) ⬝ᵥ
    (basisCoordinateMetric g e a (variation Q φ ε t) *ᵥ (deriv Q t + ε • deriv φ t))

/-- The literal scalar-entry first variation, using true entry derivatives
of the actual supplied metric and no assumed Christoffel/EL profile. -/
def firstVariationDensity (e : Module.Basis ι ℝ E) (a : M)
    (Q φ : ℝ → (ι → ℝ)) (t : ℝ) : ℝ :=
  ∑ i, ∑ j,
    (deriv φ t i * basisCoordinateMetric g e a (Q t) i j * deriv Q t j +
    deriv Q t i *
      (fderiv ℝ (fun z => basisCoordinateMetric g e a z i j) (Q t) (φ t)) * deriv Q t j +
    deriv Q t i * basisCoordinateMetric g e a (Q t) i j * deriv φ t j)

set_option backward.isDefEq.respectTransparency false in
private theorem metricEntry_contDiffOn (e : Module.Basis ι ℝ E) (a : M) (i j : ι) :
    ContDiffOn ℝ ∞ (fun z => basisCoordinateMetric g e a z i j) (basisChartTarget e a) := by
  have hm := MetricChartDensity.metricChartGram_entry_contMDiffOn g e a i j
  have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (chartAt E a).symm (chartAt E a).target := contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
  have he : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  exact (hm.comp (hi.comp he (fun z hz => hz))
    (fun z hz => (chartAt E a).map_target hz)).contDiffOn

set_option backward.isDefEq.respectTransparency false in
/-- Actual finite product/chain differentiation gives the literal Gateaux
first variation at every point of the actual chart target. Differentiating
under the time integral remains a distinct dominated-calculus obligation. -/
theorem variationEnergyIntegrand_hasDerivAt (e : Module.Basis ι ℝ E) (a : M)
    (Q φ : ℝ → (ι → ℝ)) (t : ℝ) (hQt : Q t ∈ basisChartTarget e a) :
    HasDerivAt (fun ε => variationEnergyIntegrand g e a Q φ ε t)
      (firstVariationDensity g e a Q φ t) 0 := by
  let G := basisCoordinateMetric g e a
  have hvar : HasDerivAt (fun ε => variation Q φ ε t) (φ t) 0 := by
    simpa only [variation, zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) (Q t)).add ((hasDerivAt_id (0 : ℝ)).smul_const (φ t))
  have hzero : variation Q φ 0 t = Q t := by simp only [variation, zero_smul, add_zero]
  have hentry (i j : ι) : HasDerivAt (fun ε => G (variation Q φ ε t) i j)
      (fderiv ℝ (fun z => G z i j) (Q t) (φ t)) 0 := by
    have hd := ((metricEntry_contDiffOn g e a i j) _ hQt).contDiffAt
      ((basisChartTarget_isOpen e a).mem_nhds hQt)
    have hfd : HasFDerivAt (fun z => G z i j)
        (fderiv ℝ (fun z => G z i j) (Q t)) (variation Q φ 0 t) := by
      rw [hzero]
      exact (hd.differentiableAt (by simp)).hasFDerivAt
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hvar
  have hvel (i : ι) : HasDerivAt (fun ε : ℝ => deriv Q t i + ε * deriv φ t i)
      (deriv φ t i) 0 := by
    simpa only [zero_add, one_mul] using!
      (hasDerivAt_const (0 : ℝ) (deriv Q t i)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (deriv φ t i))
  have hterm (i j : ι) : HasDerivAt
      (fun ε => (deriv Q t i + ε * deriv φ t i) * G (variation Q φ ε t) i j *
        (deriv Q t j + ε * deriv φ t j))
      (deriv φ t i * G (Q t) i j * deriv Q t j +
        deriv Q t i * (fderiv ℝ (fun z => G z i j) (Q t) (φ t)) * deriv Q t j +
        deriv Q t i * G (Q t) i j * deriv φ t j) 0 := by
    have h := ((hvel i).mul (hentry i j)).mul (hvel j)
    convert h using 1
    simp only [Pi.mul_apply, zero_mul, add_zero, hzero]
    ring
  have hs := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) => hterm i j))
  simpa only [variationEnergyIntegrand, firstVariationDensity, dotProduct, Matrix.mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, G] using hs

set_option backward.isDefEq.respectTransparency false in
/-- At every actual time-derivative point, the coordinate integrand really
IS the original tangent supplied-metric energy of the actual lifted member.
It is not a substitute energy definition detached from the manifold curve. -/
theorem variationEnergyIntegrand_eq_actualEnergy (e : Module.Basis ι ℝ E) (a : M)
    (Q φ : ℝ → (ι → ℝ)) (ε t : ℝ)
    (hQ : DifferentiableAt ℝ Q t) (hφ : DifferentiableAt ℝ φ t)
    (hz : variation Q φ ε t ∈ basisChartTarget e a) :
    variationEnergyIntegrand g e a Q φ ε t =
      curveEnergyDensity g (basisInverseChart e a ∘ variation Q φ ε) t := by
  let q := variation Q φ ε
  have htime := variation_hasDerivAt_time Q φ ε t hQ hφ
  have hp : basisInverseChart e a (q t) ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hlin : ContinuousAt (fun z : ι → ℝ => e.equivFunL.symm z) (q t) :=
    e.equivFunL.symm.continuous.continuousAt
  have hlinear : ContinuousAt (fun s : ℝ => e.equivFunL.symm (q s)) t :=
    hlin.comp htime.continuousAt
  have hinv : ContinuousAt ((chartAt E a).symm : E → M) (e.equivFunL.symm (q t)) :=
    (chartAt E a).symm.continuousOn.continuousAt ((chartAt E a).open_target.mem_nhds hz)
  have hc : ContinuousAt (basisInverseChart e a ∘ q) t := by
    have hcomp := ContinuousAt.comp (f := fun s : ℝ => e.equivFunL.symm (q s))
      (g := (chartAt E a).symm) (x := t) hinv hlinear
    simpa only [basisInverseChart, Function.comp_def] using hcomp
  have hcoord : curveCoordinates e a (basisInverseChart e a ∘ q) =ᶠ[𝓝 t] q := by
    filter_upwards [htime.continuousAt.preimage_mem_nhds
      ((basisChartTarget_isOpen e a).mem_nhds hz)] with s hs
    have htarget : e.equivFunL.symm (q s) ∈ (chartAt E a).target := hs
    change e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm (q s)))) = q s
    rw [(chartAt E a).right_inv htarget, e.equivFunL.apply_symm_apply]
  have hderiv := htime.congr_of_eventuallyEq hcoord
  have hmetric := metric_pairing_of_coordinate_hasDerivAt g e a
    (basisInverseChart e a ∘ q) t hc hp (deriv Q t + ε • deriv φ t) hderiv
  have hvalue := hcoord.eq_of_nhds
  symm
  simpa only [curveEnergyDensity, hvalue, q, variationEnergyIntegrand] using hmetric

end NumStability.Geometry.Manifold.RiemannianCoordinateVariations
