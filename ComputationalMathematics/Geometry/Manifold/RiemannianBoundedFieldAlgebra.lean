import ComputationalMathematics.Geometry.Manifold.RiemannianBoundedFieldMultiplier
import ComputationalMathematics.MeasureTheory.Function.BoundedL2Product

/-!
# Actual zero, one, addition and product algebra of bounded metric field multipliers

Generic smooth comparison is derived from
the actual scalar-L2 coefficient estimate, internal actual approximants and
equicontinuity/density. The concrete algebra then supplies every comparison
premise with actual chosen smooth sums/products. Literal AE product readouts and
the proved quantitative bounded-L2 product estimate give genuine coefficient
product convergence. Actual uniformly bounded strong operator limits preserve
composition. Zero and one use actual norm/pointwise identities.

No approximation, coefficient algebra, action or convergence profile is supplied
to the concrete algebra claims. All old norms/actions/normalized measure and
finite model endpoints are retained. Exact nonlinear gradient chain and Fisher,
graph-core/curvature extension are not asserted here.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianBoundedFieldAlgebra

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianSmoothFieldHilbert RiemannianSmoothFieldMultiplier
open RiemannianFieldCoefficientEstimate RiemannianBoundedFieldMultiplier
open NumStability.MeasureTheory.Function.BoundedL2Product

private theorem lp_zero_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ᵐ p ∂μ, |(0 : Lp ℝ 2 μ) p| ≤ 0 := by
  filter_upwards [Lp.coeFn_zero ℝ (2 : ℝ≥0∞) μ] with p hp
  simpa [hp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem smoothInclusion_readout (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := normalizedChartVolume g e) (f : C(M, ℝ))

omit [T2Space M] in
private theorem smoothInclusion_bound (C : ℝ) (f : scalarAlgebra (E := E) (M := M))
    (hf : ∀ p : M, |(f : M → ℝ) p| ≤ C) :
    ∀ᵐ p ∂normalizedChartVolume g e, |smoothInclusion g e f p| ≤ C := by
  filter_upwards [smoothInclusion_readout g e f] with p hp
  rw [hp]
  exact hf p

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
/-- Actual scalar L2 addition and absolute-value subadditivity give the actual AE coefficient bound. -/
theorem coefficient_add_bound (C D : ℝ) (u v : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C)
    (hv : ∀ᵐ p ∂normalizedChartVolume g e, |v p| ≤ D) :
    ∀ᵐ p ∂normalizedChartVolume g e, |(u + v) p| ≤ C + D := by
  filter_upwards [Lp.coeFn_add u v, hu, hv] with p hs hp hq
  rw [hs]
  change |u p + v p| ≤ C + D
  exact (abs_add_le _ _).trans (add_le_add hp hq)

omit [T2Space M] in
/-- The same actual smooth unit gives its actual AE unit bound; it is not an assumed action law. -/
theorem oneCoefficient_bound :
    ∀ᵐ p ∂normalizedChartVolume g e,
      |smoothInclusion g e (1 : scalarAlgebra (E := E) (M := M)) p| ≤ 1 := by
  apply smoothInclusion_bound g e 1 1
  intro p
  change |(1 : ℝ)| ≤ 1
  norm_num

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem smoothMultiplier_add (f h : scalarAlgebra (E := E) (M := M)) :
    smoothMultiplier g e (f + h) = smoothMultiplier g e f + smoothMultiplier g e h := by
  apply ContinuousLinearMap.ext
  intro V
  change smoothMultiplier g e (f + h) V = smoothMultiplier g e f V + smoothMultiplier g e h V
  refine (fieldInclusion_denseRange g e).induction_on V
    (isClosed_eq (smoothMultiplier g e (f + h)).continuous
      ((smoothMultiplier g e f).continuous.add (smoothMultiplier g e h).continuous)) ?_
  intro U
  rw [smoothMultiplier_fieldInclusion, smoothMultiplier_fieldInclusion,
    smoothMultiplier_fieldInclusion, ← map_add]
  apply congrArg (fieldInclusion g e)
  apply MetricField.ext
  ext p
  change ((f : M → ℝ) p + (h : M → ℝ) p) • U.value p =
    (f : M → ℝ) p • U.value p + (h : M → ℝ) p • U.value p
  exact add_smul _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- A genuine bounded smooth sequence with scalar L2 limit converges strongly to the actual constructed multiplier. -/
theorem boundedMultiplier_tendsto_of_smooth_approximation (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C)
    (B : ℝ) (hB : 0 ≤ B) (f : ℕ → scalarAlgebra (E := E) (M := M))
    (hfb : ∀ n p, |(f n : M → ℝ) p| ≤ B)
    (hf : Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 u)) (V : FieldHilbert g e) :
    Tendsto (fun n => smoothMultiplier g e (f n) V) atTop (𝓝 (boundedMultiplier g e C hC u hu V)) := by
  have hcore : ∀ U : MetricField g e,
      Tendsto (fun n => smoothMultiplier g e (f n) (fieldInclusion g e U)) atTop
        (𝓝 (boundedMultiplier g e C hC u hu (fieldInclusion g e U))) := by
    intro U
    have hd := smoothMultiplier_smoothField_difference_tendsto g e f
      (coefficientApproximation g e C hC u hu) u hf (coefficientApproximation_tendsto g e C hC u hu) U
    have hc := boundedMultiplier_core_tendsto g e C hC u hu U
    simpa only [sub_add_cancel, zero_add] using hd.add hc
  have hnorm : ∀ n, ‖(f n : C(M, ℝ))‖ ≤ B := by
    intro n
    apply (ContinuousMap.norm_le _ hB).mpr
    intro p
    simpa only [Real.norm_eq_abs] using hfb n p
  have heq : Equicontinuous (fun n (W : FieldHilbert g e) => smoothMultiplier g e (f n) W) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => B * r)
      (show Tendsto (fun r : ℝ => B * r) (𝓝 0) (𝓝 0) by
        simpa only [mul_zero] using
          (show Continuous (fun r : ℝ => B * r) from continuous_const.mul continuous_id).tendsto (0 : ℝ))
    intro X Y n
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (smoothMultiplier_norm_le g e (f n) (X - Y)).trans
      (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg _))
  exact isClosed_property (fieldInclusion_denseRange g e)
    (heq.isClosed_setOfPred_tendsto (boundedMultiplier g e C hC u hu).continuous) hcore V

set_option backward.isDefEq.respectTransparency false in
/-- The actual C=0 norm bound proves the actual zero coefficient acts by the zero operator. -/
theorem boundedMultiplier_zero :
    boundedMultiplier g e 0 (by norm_num) (0 : Lp ℝ 2 (normalizedChartVolume g e))
      (lp_zero_bound (normalizedChartVolume g e)) = 0 := by
  apply ContinuousLinearMap.ext
  intro V
  change boundedMultiplier g e 0 (by norm_num) (0 : Lp ℝ 2 (normalizedChartVolume g e))
    (lp_zero_bound (normalizedChartVolume g e)) V = 0
  apply norm_eq_zero.mp
  have hb := boundedMultiplier_norm_le g e 0 (by norm_num)
    (0 : Lp ℝ 2 (normalizedChartVolume g e)) (lp_zero_bound (normalizedChartVolume g e)) V
  nlinarith [norm_nonneg (boundedMultiplier g e 0 (by norm_num)
    (0 : Lp ℝ 2 (normalizedChartVolume g e)) (lp_zero_bound (normalizedChartVolume g e)) V)]

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth-unit agreement and the proved literal smooth unit law give the actual measurable unit action. -/
theorem boundedMultiplier_one :
    boundedMultiplier g e 1 (by norm_num)
      (smoothInclusion g e (1 : scalarAlgebra (E := E) (M := M))) (oneCoefficient_bound g e) =
        ContinuousLinearMap.id ℝ (FieldHilbert g e) := by
  rw [boundedMultiplier_on_smooth, smoothMultiplier_one]

set_option backward.isDefEq.respectTransparency false in
/-- Actual internal bounded smooth sums and genuine scalar L2 addition prove coefficient additivity. -/
theorem boundedMultiplier_add (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (u v : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C)
    (hv : ∀ᵐ p ∂normalizedChartVolume g e, |v p| ≤ D) :
    boundedMultiplier g e (C + D) (add_nonneg hC hD) (u + v) (coefficient_add_bound g e C D u v hu hv) =
      boundedMultiplier g e C hC u hu + boundedMultiplier g e D hD v hv := by
  let f := coefficientApproximation g e C hC u hu
  let h := coefficientApproximation g e D hD v hv
  have hb : ∀ n p, |((f n + h n : scalarAlgebra (E := E) (M := M)) : M → ℝ) p| ≤ C + D := by
    intro n p
    change |(f n : M → ℝ) p + (h n : M → ℝ) p| ≤ C + D
    exact (abs_add_le _ _).trans (add_le_add
      (coefficientApproximation_bound g e C hC u hu n p)
      (coefficientApproximation_bound g e D hD v hv n p))
  have hlim : Tendsto (fun n => smoothInclusion g e (f n + h n)) atTop (𝓝 (u + v)) := by
    simpa only [map_add] using
      (coefficientApproximation_tendsto g e C hC u hu).add (coefficientApproximation_tendsto g e D hD v hv)
  apply ContinuousLinearMap.ext
  intro V
  change boundedMultiplier g e (C + D) (add_nonneg hC hD) (u + v)
    (coefficient_add_bound g e C D u v hu hv) V = boundedMultiplier g e C hC u hu V +
      boundedMultiplier g e D hD v hv V
  have hl := boundedMultiplier_tendsto_of_smooth_approximation g e (C + D) (add_nonneg hC hD)
    (u + v) (coefficient_add_bound g e C D u v hu hv) (C + D) (add_nonneg hC hD)
    (fun n => f n + h n) hb hlim V
  have hr := (boundedMultiplier_tendsto g e C hC u hu V).add
    (boundedMultiplier_tendsto g e D hD v hv V)
  have he : ∀ n, smoothMultiplier g e (f n + h n) V =
      smoothMultiplier g e (f n) V + smoothMultiplier g e (h n) V := by
    intro n
    rw [smoothMultiplier_add]
    rfl
  exact tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun n => (he n).symm))

set_option backward.isDefEq.respectTransparency false in
/-- Actual bounded L2 product convergence and actual uniformly bounded strong limits prove the operator product law. -/
theorem boundedMultiplier_product (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (u v : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C)
    (hv : ∀ᵐ p ∂normalizedChartVolume g e, |v p| ≤ D) :
    boundedMultiplier g e (C * D) (mul_nonneg hC hD)
      (coefficientProduct (normalizedChartVolume g e) C u hu v)
      (coefficientProduct_bound (normalizedChartVolume g e) C D hC u v hu hv) =
      (boundedMultiplier g e C hC u hu).comp (boundedMultiplier g e D hD v hv) := by
  let f := coefficientApproximation g e C hC u hu
  let h := coefficientApproximation g e D hD v hv
  have hf : ∀ n, ∀ᵐ p ∂normalizedChartVolume g e, |smoothInclusion g e (f n) p| ≤ C :=
    fun n => smoothInclusion_bound g e C (f n) (coefficientApproximation_bound g e C hC u hu n)
  have hp : ∀ n, coefficientProduct (normalizedChartVolume g e) C (smoothInclusion g e (f n)) (hf n)
      (smoothInclusion g e (h n)) = smoothInclusion g e (f n * h n) := by
    intro n
    apply Lp.ext
    filter_upwards [coefficientProduct_readout (normalizedChartVolume g e) C
        (smoothInclusion g e (f n)) (hf n) (smoothInclusion g e (h n)),
      smoothInclusion_readout g e (f n), smoothInclusion_readout g e (h n),
      smoothInclusion_readout g e (f n * h n)] with p hprod hfr hhr hpr
    rw [hprod, hpr, hfr, hhr]
    rfl
  have hlim : Tendsto (fun n => smoothInclusion g e (f n * h n)) atTop
      (𝓝 (coefficientProduct (normalizedChartVolume g e) C u hu v)) := by
    have hh := coefficientProduct_tendsto (normalizedChartVolume g e) C D hC hD
      (fun n => smoothInclusion g e (f n)) (fun n => smoothInclusion g e (h n)) u v hf hu hv
      (coefficientApproximation_tendsto g e C hC u hu) (coefficientApproximation_tendsto g e D hD v hv)
    exact hh.congr' (Eventually.of_forall hp)
  have hb : ∀ n p, |((f n * h n : scalarAlgebra (E := E) (M := M)) : M → ℝ) p| ≤ C * D := by
    intro n p
    change |(f n : M → ℝ) p * (h n : M → ℝ) p| ≤ C * D
    rw [abs_mul]
    exact mul_le_mul (coefficientApproximation_bound g e C hC u hu n p)
      (coefficientApproximation_bound g e D hD v hv n p) (abs_nonneg _) hC
  have hnorm : ∀ n, ‖(f n : C(M, ℝ))‖ ≤ C := by
    intro n
    apply (ContinuousMap.norm_le _ hC).mpr
    intro p
    simpa only [Real.norm_eq_abs] using coefficientApproximation_bound g e C hC u hu n p
  apply ContinuousLinearMap.ext
  intro V
  change boundedMultiplier g e (C * D) (mul_nonneg hC hD)
      (coefficientProduct (normalizedChartVolume g e) C u hu v)
      (coefficientProduct_bound (normalizedChartVolume g e) C D hC u v hu hv) V =
        boundedMultiplier g e C hC u hu (boundedMultiplier g e D hD v hv V)
  have hl := boundedMultiplier_tendsto_of_smooth_approximation g e (C * D) (mul_nonneg hC hD)
    (coefficientProduct (normalizedChartVolume g e) C u hu v)
    (coefficientProduct_bound (normalizedChartVolume g e) C D hC u v hu hv)
    (C * D) (mul_nonneg hC hD) (fun n => f n * h n) hb hlim V
  have hnormH : Tendsto (fun n => ‖smoothMultiplier g e (h n) V - boundedMultiplier g e D hD v hv V‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using ((boundedMultiplier_tendsto g e D hD v hv V).sub_const
      (boundedMultiplier g e D hD v hv V)).norm
  have hnormF : Tendsto (fun n => ‖smoothMultiplier g e (f n) (boundedMultiplier g e D hD v hv V) -
      boundedMultiplier g e C hC u hu (boundedMultiplier g e D hD v hv V)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using
      ((boundedMultiplier_tendsto g e C hC u hu (boundedMultiplier g e D hD v hv V)).sub_const
        (boundedMultiplier g e C hC u hu (boundedMultiplier g e D hD v hv V))).norm
  have herr : ∀ n, ‖smoothMultiplier g e (f n * h n) V -
      boundedMultiplier g e C hC u hu (boundedMultiplier g e D hD v hv V)‖ ≤
      C * ‖smoothMultiplier g e (h n) V - boundedMultiplier g e D hD v hv V‖ +
      ‖smoothMultiplier g e (f n) (boundedMultiplier g e D hD v hv V) -
        boundedMultiplier g e C hC u hu (boundedMultiplier g e D hD v hv V)‖ := by
    intro n
    rw [smoothMultiplier_mul]
    change ‖smoothMultiplier g e (f n) (smoothMultiplier g e (h n) V) - _‖ ≤ _
    calc
      _ ≤ ‖smoothMultiplier g e (f n) (smoothMultiplier g e (h n) V) -
          smoothMultiplier g e (f n) (boundedMultiplier g e D hD v hv V)‖ + _ := by
        simpa only [dist_eq_norm] using dist_triangle
          (smoothMultiplier g e (f n) (smoothMultiplier g e (h n) V))
          (smoothMultiplier g e (f n) (boundedMultiplier g e D hD v hv V))
          (boundedMultiplier g e C hC u hu (boundedMultiplier g e D hD v hv V))
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        rw [← map_sub]
        exact (smoothMultiplier_norm_le g e (f n) _).trans
          (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg _))
  have hd : Tendsto (fun n => smoothMultiplier g e (f n * h n) V -
      boundedMultiplier g e C hC u hu (boundedMultiplier g e D hD v hv V)) atTop (𝓝 0) := by
    apply squeeze_zero_norm herr
    simpa only [mul_zero, add_zero] using (hnormH.const_mul C).add hnormF
  have hr := hd.add_const (boundedMultiplier g e C hC u hu (boundedMultiplier g e D hD v hv V))
  exact tendsto_nhds_unique hl (by simpa only [sub_add_cancel, zero_add] using hr)

end NumStability.Geometry.Manifold.RiemannianBoundedFieldAlgebra
