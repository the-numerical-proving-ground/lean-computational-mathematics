import ComputationalMathematics.Geometry.Manifold.RiemannianWeightedBochner
import ComputationalMathematics.Geometry.Manifold.RiemannianFieldCoefficientEstimate
import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradient
import ComputationalMathematics.MeasureTheory.Function.BoundedL2Product
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatGraphEnergyApproximation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Actual smooth-test weak Bochner form on the heat graph

The fixed smooth test readout is a genuine adjoint of the actual coefficient
multiplication extension. The weak quadratic form is continuous in the existing
energy norm and original Laplacian L2 norm. Two genuine Green identities rewrite
the actual smooth Gamma2 integral into this form. Actual smooth graph-energy
approximation then transfers the geometric completed-Ricci inequality to heat.
No reciprocal-heat test, Fisher time derivative or logarithmic Sobolev result is
asserted. No tangent/model/Lp/energy/field norm or scalar instance is replaced.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace NumStability.Geometry.Manifold.RiemannianSmoothTestWeakBochner
open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianL2
open RiemannianLaplacianSmoothLinear RiemannianEnergyHilbert
open RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianSmoothFieldHilbert RiemannianSmoothFieldMultiplier
open RiemannianFieldCoefficientEstimate RiemannianCompletedGradient
open RiemannianHeatEnergyRange RiemannianRealHeat
open FiniteModelRiemannianGradient FiniteModelRiemannianLaplacian
open FiniteModelLaplacianCalculus FiniteModelMetricBochner FiniteModelNormalizedLaplacian
open FiniteModelUnitTangentCompactness
open NumStability.MeasureTheory.Function.BoundedL2Product
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
private abbrev H := Lp ℝ 2 (normalizedChartVolume g e)
private abbrev sv (f : scalarAlgebra (E := E) (M := M)) : energyHilbert g e :=
  ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) : energyHilbert g e)

private theorem inclusion_dense : DenseRange (smoothInclusion g e) := by
  change DenseRange (fun f : scalarAlgebra (E := E) (M := M) =>
    normalizedContinuousToL2 g e (f : C(M, ℝ)))
  exact normalizedChartVolume_smooth_toLp_denseRange g e

private def gradField (h : scalarAlgebra (E := E) (M := M)) : MetricField g e :=
  ⟨⟨globalGradient g (h : M → ℝ), globalGradient_contMDiff g _ h.property⟩⟩

set_option backward.isDefEq.respectTransparency false in
private def coefficientFieldLinear (U : MetricField g e) :
    scalarAlgebra (E := E) (M := M) →ₗ[ℝ] FieldHilbert g e where
  toFun f := fieldInclusion g e (multiplyField g e f U)
  map_add' f h := by
    rw [← map_add]
    congr 1
    apply MetricField.ext
    ext p
    change ((f : M → ℝ) p + (h : M → ℝ) p) • U.value p =
      (f : M → ℝ) p • U.value p + (h : M → ℝ) p • U.value p
    exact add_smul _ _ _
  map_smul' c f := by
    rw [← map_smul]
    congr 1
    apply MetricField.ext
    ext p
    change (c * (f : M → ℝ) p) • U.value p = c • ((f : M → ℝ) p • U.value p)
    exact mul_smul _ _ _

omit [T2Space M] in
private theorem coefficientField_bound (U : MetricField g e) :
    ∃ K : ℝ, ∀ f, ‖coefficientFieldLinear g e U f‖ ≤ K * ‖smoothInclusion g e f‖ := by
  obtain ⟨K, _hK, hbound⟩ := smoothMultiplier_difference_l2_bound g e U
  have hz : multiplyField g e (0 : scalarAlgebra (E := E) (M := M)) U = 0 := by
    apply MetricField.ext
    ext p
    change (0 : ℝ) • U.value p = 0
    exact zero_smul _ _
  refine ⟨K, fun f => ?_⟩
  have hb := hbound f 0
  have hF0 : fieldInclusion g e (0 : MetricField g e) = 0 :=
    LinearMap.map_zero (fieldInclusion g e).toLinearMap
  have hI0 : smoothInclusion g e (0 : scalarAlgebra (E := E) (M := M)) = 0 :=
    LinearMap.map_zero (smoothInclusion g e)
  rw [smoothMultiplier_fieldInclusion, smoothMultiplier_fieldInclusion,
    hz, hF0, sub_zero, hI0, sub_zero] at hb
  exact hb

/-- Actual scalar-L2 to field multiplication by the fixed smooth gradient. -/
def gradientCoefficient (h : scalarAlgebra (E := E) (M := M)) :
    H g e →L[ℝ] FieldHilbert g e :=
  (coefficientFieldLinear g e (gradField g e h)).extendOfNorm (smoothInclusion g e)

/-- Actual smooth-test contraction, constructed by Riesz adjoint. -/
def gradientReadout (h : scalarAlgebra (E := E) (M := M)) :
    FieldHilbert g e →L[ℝ] H g e := (gradientCoefficient g e h).adjoint

private theorem gradientCoefficient_on_smooth
    (h b : scalarAlgebra (E := E) (M := M)) :
    gradientCoefficient g e h (smoothInclusion g e b) =
      fieldInclusion g e (multiplyField g e b (gradField g e h)) :=
  LinearMap.extendOfNorm_eq (inclusion_dense g e)
    (coefficientField_bound g e (gradField g e h)) b

private def gammaFunction (h f : scalarAlgebra (E := E) (M := M)) :
    scalarAlgebra (E := E) (M := M) :=
  let hc := gamma_contMDiff g
    (⟨(h : M → ℝ), h.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (⟨(f : M → ℝ), f.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
  ⟨⟨gamma g h f, hc.continuous⟩, hc⟩

omit [T2Space M] in
private theorem gradientImage_field (f : scalarAlgebra (E := E) (M := M)) :
    gradientImage g e f = fieldInclusion g e (gradField g e f) := rfl

/-- Genuine field pairing and scalar-L2 density prove the literal Gamma readout. -/
theorem gradientReadout_on_smooth
    (h f : scalarAlgebra (E := E) (M := M)) :
    gradientReadout g e h (gradientImage g e f) = smoothInclusion g e (gammaFunction g h f) := by
  apply ext_inner_right ℝ
  intro v
  refine (inclusion_dense g e).induction_on v ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  · intro b
    change inner ℝ ((gradientCoefficient g e h).adjoint (gradientImage g e f))
        (smoothInclusion g e b) =
      inner ℝ (smoothInclusion g e (gammaFunction g h f)) (smoothInclusion g e b)
    rw [ContinuousLinearMap.adjoint_inner_left]
    erw [gradientCoefficient_on_smooth g e h b]
    rw [gradientImage_field, fieldInclusion_inner, inner_smoothInclusion]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change g.inner p (globalGradient g (f : M → ℝ) p)
        ((b : M → ℝ) p • globalGradient g (h : M → ℝ) p) =
        g.inner p (globalGradient g (h : M → ℝ) p)
          (globalGradient g (f : M → ℝ) p) * (b : M → ℝ) p
      simp only [map_smul, smul_eq_mul]
      rw [g.symm p (globalGradient g (f : M → ℝ) p) (globalGradient g (h : M → ℝ) p)]
      ring

omit [T2Space M] in
private theorem inclusion_readout (h : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e h : M → ℝ) =ᵐ[normalizedChartVolume g e] (h : M → ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := normalizedChartVolume g e) (h : C(M, ℝ))

omit [T2Space M] in
private theorem inclusion_bound (h : scalarAlgebra (E := E) (M := M)) :
    ∀ᵐ p ∂normalizedChartVolume g e, |smoothInclusion g e h p| ≤ ‖(h : C(M, ℝ))‖ := by
  filter_upwards [inclusion_readout g e h] with p hp
  rw [hp]
  simpa only [Real.norm_eq_abs] using (h : C(M, ℝ)).norm_coe_le_norm p

private def scalarMultiplyLinear (h : scalarAlgebra (E := E) (M := M)) : H g e →ₗ[ℝ] H g e where
  toFun v := coefficientProduct (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖
    (smoothInclusion g e h) (inclusion_bound g e h) v
  map_add' v w := by
    apply Lp.ext
    filter_upwards [coefficientProduct_readout (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖
      (smoothInclusion g e h) (inclusion_bound g e h) (v + w),
      coefficientProduct_readout (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖
        (smoothInclusion g e h) (inclusion_bound g e h) v,
      coefficientProduct_readout (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖
        (smoothInclusion g e h) (inclusion_bound g e h) w,
      Lp.coeFn_add v w, Lp.coeFn_add
        (coefficientProduct (normalizedChartVolume g e) _ (smoothInclusion g e h) (inclusion_bound g e h) v)
        (coefficientProduct (normalizedChartVolume g e) _ (smoothInclusion g e h) (inclusion_bound g e h) w)]
      with p ha hb hc hd he
    rw [ha, he]
    change smoothInclusion g e h p * (v + w) p =
      coefficientProduct (normalizedChartVolume g e) _ _ _ v p +
        coefficientProduct (normalizedChartVolume g e) _ _ _ w p
    rw [hb, hc, hd]
    change smoothInclusion g e h p * (v p + w p) =
      smoothInclusion g e h p * v p + smoothInclusion g e h p * w p
    ring
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [coefficientProduct_readout (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖
      (smoothInclusion g e h) (inclusion_bound g e h) (c • v),
      coefficientProduct_readout (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖
        (smoothInclusion g e h) (inclusion_bound g e h) v,
      Lp.coeFn_smul c v, Lp.coeFn_smul c
        (coefficientProduct (normalizedChartVolume g e) _ (smoothInclusion g e h) (inclusion_bound g e h) v)]
      with p ha hb hc hd
    change coefficientProduct (normalizedChartVolume g e) _ _ _ (c • v) p =
      (c • coefficientProduct (normalizedChartVolume g e) _ _ _ v) p
    rw [ha, hd]
    change smoothInclusion g e h p * (c • v) p =
      c * coefficientProduct (normalizedChartVolume g e) _ _ _ v p
    rw [hb, hc]
    change smoothInclusion g e h p * (c * v p) = c * (smoothInclusion g e h p * v p)
    ring

/-- Actual multiplication by the fixed smooth scalar, in original Lp2. -/
def scalarMultiplier (h : scalarAlgebra (E := E) (M := M)) : H g e →L[ℝ] H g e :=
  (scalarMultiplyLinear g e h).mkContinuous ‖(h : C(M, ℝ))‖ (fun v => by
    exact (Lp.norm_smul_le (r := (2 : ℝ≥0∞))
      (boundedInfinity (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖
        (smoothInclusion g e h) (inclusion_bound g e h)) v).trans
      (mul_le_mul_of_nonneg_right
        (norm_boundedInfinity_le (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖ (norm_nonneg _)
          (smoothInclusion g e h) (inclusion_bound g e h)) (norm_nonneg v)))

omit [T2Space M] in
private theorem scalarMultiplier_on_smooth (h f : scalarAlgebra (E := E) (M := M)) :
    scalarMultiplier g e h (smoothInclusion g e f) = smoothInclusion g e (h * f) := by
  apply Lp.ext
  filter_upwards [coefficientProduct_readout (normalizedChartVolume g e) ‖(h : C(M, ℝ))‖
    (smoothInclusion g e h) (inclusion_bound g e h) (smoothInclusion g e f),
    inclusion_readout g e h, inclusion_readout g e f, inclusion_readout g e (h * f)]
    with p hp hh hf hprod
  change coefficientProduct (normalizedChartVolume g e) _ _ _ _ p = _
  rw [hp, hprod, hh, hf]
  rfl

omit [T2Space M] in
private theorem weighted_gradient_inner (h f : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (gradientImage g e f) (smoothMultiplier g e h (gradientImage g e f)) =
      ∫ p, (h : M → ℝ) p * gamma g f f p ∂normalizedChartVolume g e := by
  rw [gradientImage_field, smoothMultiplier_fieldInclusion, fieldInclusion_inner]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change g.inner p (globalGradient g (f : M → ℝ) p)
      ((h : M → ℝ) p • globalGradient g (f : M → ℝ) p) = _
    simp only [map_smul, smul_eq_mul]
    rfl

/-- The literal graph-continuous weak Bochner quadratic expression. -/
def weakBochnerForm (h : scalarAlgebra (E := E) (M := M))
    (U : energyHilbert g e) (v : H g e) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (completedGradient g e U)
    (smoothMultiplier g e (smoothLaplacian g h) (completedGradient g e U)) +
    inner ℝ v (scalarMultiplier g e h v) +
    inner ℝ v (gradientReadout g e h (completedGradient g e U))

/-- Original energy and Laplacian L2 strong convergence control all three terms. -/
theorem continuous_weakBochnerForm (h : scalarAlgebra (E := E) (M := M)) :
    Continuous (fun z : energyHilbert g e × H g e => weakBochnerForm g e h z.1 z.2) := by
  have hD : Continuous (fun z : energyHilbert g e × H g e => completedGradient g e z.1) :=
    (completedGradient g e).continuous.comp continuous_fst
  exact (((continuous_const.mul
    (hD.inner ((smoothMultiplier g e (smoothLaplacian g h)).continuous.comp hD))).add
    (continuous_snd.inner ((scalarMultiplier g e h).continuous.comp continuous_snd))).add
    (continuous_snd.inner ((gradientReadout g e h).continuous.comp hD)))

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem gamma_product (h l f : scalarAlgebra (E := E) (M := M)) (p : M) :
    gamma g (h * l) f p = (h : M → ℝ) p * gamma g f l p +
      (l : M → ℝ) p * gamma g h f p := by
  unfold gamma
  change g.inner p (globalGradient g ((h : M → ℝ) * (l : M → ℝ)) p)
    (globalGradient g (f : M → ℝ) p) = _
  rw [globalGradient_mul g h l h.property l.property p]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [g.symm p (globalGradient g (l : M → ℝ) p) (globalGradient g (f : M → ℝ) p)]

omit [T2Space M] in
private theorem cint (F : M → ℝ) (hF : Continuous F) :
    Integrable F (normalizedChartVolume g e) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option backward.isDefEq.respectTransparency false in
/-- Two genuine normalized Green identities give the literal scalar weighted
Bochner expression, without any completed-form or weak-domain hypothesis. -/
theorem integral_weight_mul_gamma2_eq (h f : scalarAlgebra (E := E) (M := M)) :
    (∫ p, (h : M → ℝ) p * gamma2 g f p ∂normalizedChartVolume g e) =
      (1 / 2 : ℝ) * (∫ p, globalLaplacian g h p * gamma g f f p
        ∂normalizedChartVolume g e) +
        (∫ p, (h : M → ℝ) p * (globalLaplacian g f p) ^ 2
          ∂normalizedChartVolume g e) +
        ∫ p, globalLaplacian g f p * gamma g h f p ∂normalizedChartVolume g e := by
  let q := gammaFunction g f f
  let l := smoothLaplacian g f
  have hIq : Integrable (fun p => (h : M → ℝ) p * globalLaplacian g (gamma g f f) p)
      (normalizedChartVolume g e) :=
    (normalizedLaplacian_green_identity g e h (gamma g f f) h.property q.property).1
  have hIx : Integrable (fun p => (h : M → ℝ) p * gamma g f l p)
      (normalizedChartVolume g e) :=
    cint g e _ ((h : C(M, ℝ)).continuous.mul (gammaFunction g f l).val.continuous)
  have hIc : Integrable (fun p => (l : M → ℝ) p * gamma g h f p)
      (normalizedChartVolume g e) :=
    cint g e _ ((l : C(M, ℝ)).continuous.mul (gammaFunction g h f).val.continuous)
  have hsym := (normalizedLaplacian_integral_symm g e h q h.property q.property).2.2
  have hG := (normalizedLaplacian_green_identity g e (h * l) f
    (h * l).property f.property).2.2
  have hpair : (∫ p, gamma g (h * l) f p ∂normalizedChartVolume g e) =
      (∫ p, (h : M → ℝ) p * gamma g f l p ∂normalizedChartVolume g e) +
        ∫ p, (l : M → ℝ) p * gamma g h f p ∂normalizedChartVolume g e := by
    rw [← integral_add hIx hIc]
    exact integral_congr_ae (Eventually.of_forall fun p => gamma_product g h l f p)
  change (∫ p, ((h : M → ℝ) * (l : M → ℝ)) p *
      globalLaplacian g (f : M → ℝ) p ∂normalizedChartVolume g e) =
    -(∫ p, gamma g ((h : M → ℝ) * (l : M → ℝ))
      (f : M → ℝ) p ∂normalizedChartVolume g e) at hG
  rw [hpair] at hG
  have hG' : (∫ p, (h : M → ℝ) p * (globalLaplacian g f p) ^ 2
      ∂normalizedChartVolume g e) =
      -((∫ p, (h : M → ℝ) p * gamma g f l p ∂normalizedChartVolume g e) +
        ∫ p, globalLaplacian g f p * gamma g h f p ∂normalizedChartVolume g e) := by
    calc
      _ = ∫ p, ((h : M → ℝ) * (l : M → ℝ)) p *
          globalLaplacian g f p ∂normalizedChartVolume g e := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by
          change (h : M → ℝ) p * (globalLaplacian g f p) ^ 2 =
            ((h : M → ℝ) p * globalLaplacian g f p) * globalLaplacian g f p
          ring
      _ = _ := by simpa only [l, smoothLaplacian_apply] using hG
  have hmain : (∫ p, (h : M → ℝ) p * gamma2 g f p ∂normalizedChartVolume g e) =
      (1 / 2 : ℝ) * (∫ p, (h : M → ℝ) p * globalLaplacian g (gamma g f f) p
        ∂normalizedChartVolume g e) -
        ∫ p, (h : M → ℝ) p * gamma g f l p ∂normalizedChartVolume g e := by
    rw [← integral_const_mul, ← integral_sub (hIq.const_mul (1 / 2 : ℝ)) hIx]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change (h : M → ℝ) p *
          ((1 / 2 : ℝ) * globalLaplacian g (gamma g f f) p -
            gamma g (f : M → ℝ) (globalLaplacian g (f : M → ℝ)) p) =
        (1 / 2 : ℝ) * ((h : M → ℝ) p * globalLaplacian g (gamma g f f) p) -
          (h : M → ℝ) p * gamma g (f : M → ℝ) (globalLaplacian g (f : M → ℝ)) p
      ring
  have hQ : (∫ p, (h : M → ℝ) p * globalLaplacian g (gamma g f f) p
      ∂normalizedChartVolume g e) =
      ∫ p, globalLaplacian g h p * gamma g f f p ∂normalizedChartVolume g e :=
    hsym.trans (integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _))
  rw [hmain, hQ]
  linarith only [hG']

/-- Genuine normalized Green twice, with all integrability derived, rewrites
smooth Gamma2 into the exact three graph-continuous weighted terms. -/
theorem smooth_weakBochner_identity (h f : scalarAlgebra (E := E) (M := M)) :
    (∫ p, (h : M → ℝ) p * gamma2 g f p ∂normalizedChartVolume g e) =
      weakBochnerForm g e h (sv g e f) (smoothInclusion g e (smoothLaplacian g f)) := by
  let l := smoothLaplacian g f
  have hL : (∫ p, (h : M → ℝ) p * (globalLaplacian g f p) ^ 2
      ∂normalizedChartVolume g e) =
      inner ℝ (smoothInclusion g e l) (scalarMultiplier g e h (smoothInclusion g e l)) := by
    rw [scalarMultiplier_on_smooth, inner_smoothInclusion]
    apply integral_congr_ae
    filter_upwards with p
    change (h : M → ℝ) p * (globalLaplacian g (f : M → ℝ) p) ^ 2 =
      (smoothLaplacian g f : M → ℝ) p *
        ((h : M → ℝ) p * (smoothLaplacian g f : M → ℝ) p)
    rw [smoothLaplacian_apply]
    ring
  have hC : (∫ p, globalLaplacian g f p * gamma g h f p
      ∂normalizedChartVolume g e) =
      inner ℝ (smoothInclusion g e l) (gradientReadout g e h (gradientImage g e f)) := by
    rw [gradientReadout_on_smooth, inner_smoothInclusion]
    rfl
  rw [integral_weight_mul_gamma2_eq, hL, hC]
  unfold weakBochnerForm
  rw [completedGradient_on_smooth, weighted_gradient_inner]
  rfl

/-- The actual pointwise geometric Bochner lower bound supplies the smooth
weak inequality for every genuinely nonnegative smooth test. -/
theorem smooth_weakBochner_lower (h f : scalarAlgebra (E := E) (M := M))
    (hh : ∀ p, 0 ≤ (h : M → ℝ) p) :
    completedRicciLowerConstant g *
      inner ℝ (completedGradient g e (sv g e f))
        (smoothMultiplier g e h (completedGradient g e (sv g e f))) ≤
      weakBochnerForm g e h (sv g e f) (smoothInclusion g e (smoothLaplacian g f)) := by
  rw [← smooth_weakBochner_identity, completedGradient_on_smooth, weighted_gradient_inner,
    ← integral_const_mul]
  have hI : Integrable (fun p => completedRicciLowerConstant g *
      ((h : M → ℝ) p * gamma g f f p)) (normalizedChartVolume g e) :=
    (cint g e _ ((h : C(M, ℝ)).continuous.mul (gammaFunction g f f).val.continuous)).const_mul _
  have hII : Integrable (fun p => (h : M → ℝ) p * gamma2 g f p)
      (normalizedChartVolume g e) := by
    let q := gammaFunction g f f
    have hc : Continuous (gamma2 g f) :=
      (continuous_const.mul (globalLaplacian_contMDiff g (gamma g f f) q.property).continuous).sub
        (gammaFunction g f (smoothLaplacian g f)).val.continuous
    exact cint g e _ ((h : C(M, ℝ)).continuous.mul hc)
  apply integral_mono hI hII
  intro p
  have hb := gamma2_ge_completedRicci_mul_gamma g
    (⟨(f : M → ℝ), f.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) p
  change completedRicciLowerConstant g * gamma g (f : M → ℝ) (f : M → ℝ) p ≤
    gamma2 g (f : M → ℝ) p at hb
  change completedRicciLowerConstant g * ((h : M → ℝ) p * gamma g f f p) ≤
    (h : M → ℝ) p * gamma2 g f p
  calc
    _ = (h : M → ℝ) p * (completedRicciLowerConstant g * gamma g f f p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (hh p)

/-- Closure of the actual smooth weak inequality uses only proved continuity
of these concrete terms and ordinary simultaneous strong limits. -/
theorem weakBochner_lower_of_smooth_limits
    (h : scalarAlgebra (E := E) (M := M)) (hh : ∀ p, 0 ≤ (h : M → ℝ) p)
    (f : ℕ → scalarAlgebra (E := E) (M := M)) (U : energyHilbert g e) (v : H g e)
    (hU : Tendsto (fun k => sv g e (f k)) atTop (𝓝 U))
    (hv : Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (f k))) atTop (𝓝 v)) :
    completedRicciLowerConstant g * inner ℝ (completedGradient g e U)
      (smoothMultiplier g e h (completedGradient g e U)) ≤ weakBochnerForm g e h U v := by
  have hD : Continuous (fun z : energyHilbert g e × H g e => completedGradient g e z.1) :=
    (completedGradient g e).continuous.comp continuous_fst
  have hM : Continuous (fun z : energyHilbert g e × H g e =>
      smoothMultiplier g e h (completedGradient g e z.1)) :=
    (smoothMultiplier g e h).continuous.comp hD
  have hPair : Continuous (fun z : energyHilbert g e × H g e =>
      inner ℝ (completedGradient g e z.1)
        (smoothMultiplier g e h (completedGradient g e z.1))) := hD.inner hM
  have hLeft : Continuous (fun z : energyHilbert g e × H g e =>
      completedRicciLowerConstant g * inner ℝ (completedGradient g e z.1)
        (smoothMultiplier g e h (completedGradient g e z.1))) := continuous_const.mul hPair
  have hRight : Continuous (fun z : energyHilbert g e × H g e =>
      weakBochnerForm g e h z.1 z.2) := continuous_weakBochnerForm g e h
  have ht : Tendsto (fun k => (sv g e (f k),
      smoothInclusion g e (smoothLaplacian g (f k)))) atTop (𝓝 (U, v)) := hU.prodMk_nhds hv
  have hLeftLimit := (hLeft.tendsto (U, v)).comp ht
  have hRightLimit := (hRight.tendsto (U, v)).comp ht
  exact le_of_tendsto_of_tendsto hLeftLimit hRightLimit
    (Eventually.of_forall fun k => smooth_weakBochner_lower g e h (f k) hh)

/-- The genuine actual positive-time heat values satisfy the fixed-smooth-test
weak Bochner inequality. The actual canonical graph-energy bridge supplies the
same simultaneous smooth limits; no pending-parent normal is assumed. -/
theorem actual_heat_weakBochner_lower
    (h : scalarAlgebra (E := E) (M := M)) (hh : ∀ p, 0 ≤ (h : M → ℝ) p)
    (u : H g e) {t : ℝ} (ht : 0 < t) :
    completedRicciLowerConstant g * inner ℝ
      (completedGradient g e (metricHeatEnergyLift g e t u))
      (smoothMultiplier g e h (completedGradient g e (metricHeatEnergyLift g e t u))) ≤
      weakBochnerForm g e h (metricHeatEnergyLift g e t u) (metricHeatWeakLaplacian g e t u) := by
  obtain ⟨f, _hI, hL, hE, _hD⟩ :=
    RiemannianHeatGraphEnergyApproximation.exists_heat_smooth_graph_energy_approximation g e u ht
  exact weakBochner_lower_of_smooth_limits g e h hh f _ _ hE hL

end NumStability.Geometry.Manifold.RiemannianSmoothTestWeakBochner
