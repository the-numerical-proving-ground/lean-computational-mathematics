import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothFieldHilbert
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Actual smooth scalar multiplication on the metric field Hilbert space

The literal smooth tangent field fV has
integrated metric norm at most the actual continuous supnorm of f times that
of V. The actual quotient/completion inclusion is norm preserving and dense.
Mathlib's norm-controlled linear extension constructs the multiplier on the
same field Hilbert space and proves its literal smooth-field readout. Density
proves its unit, composition and real inner-symmetry laws.

No bounded-action, multiplier, field-integrability or Gamma profile is supplied;
all old model/tangent/L2/energy norms remain unchanged, including finite model
dimension zero. Bounded measurable multipliers, exact nonlinear chains, Fisher
identification and graph-core/curvature extension remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianSmoothFieldMultiplier

open SmoothScalarDensity RiemannianVolumeGluing RiemannianSmoothFieldHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

set_option backward.isDefEq.respectTransparency false in
private theorem field_norm_sq (U : MetricField g e) :
    ‖U‖ ^ 2 = ∫ p, g.inner p (U.value p) (U.value p) ∂normalizedChartVolume g e := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

/-- The actual zero-norm quotient and completion preserve the original NEW field seminorm. -/
theorem fieldInclusion_norm (U : MetricField g e) : ‖fieldInclusion g e U‖ = ‖U‖ := by
  have h : ‖fieldInclusion g e U‖ ^ 2 = ‖U‖ ^ 2 := by
    rw [fieldInclusion_norm_sq, field_norm_sq]
  nlinarith [norm_nonneg (fieldInclusion g e U), norm_nonneg U]

set_option backward.isDefEq.respectTransparency false in
/-- Actual quotient surjectivity and actual completion density give dense image of the SAME inclusion. -/
theorem fieldInclusion_denseRange : DenseRange (fieldInclusion g e) := by
  change DenseRange (fun U : MetricField g e =>
    ((SeparationQuotient.mk U : SeparatedField g e) : FieldHilbert g e))
  exact UniformSpace.Completion.denseRange_coe.comp
    (SeparationQuotient.surjective_mk.denseRange)
    (UniformSpace.Completion.toComplL : SeparatedField g e →L[ℝ] FieldHilbert g e).continuous

/-- Literal pointwise multiplication of an actual smooth scalar and actual smooth tangent field. -/
def multiplyField (f : scalarAlgebra (E := E) (M := M)) (U : MetricField g e) : MetricField g e :=
  ⟨{ toFun := fun p => (f : M → ℝ) p • U.value p
     contMDiff_toFun := f.property.smul_section U.value.contMDiff }⟩

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [CompactSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [Fintype ι] [DecidableEq ι] in
private theorem metric_diag_nonneg (U : MetricField g e) (p : M) :
    0 ≤ g.inner p (U.value p) (U.value p) := by
  by_cases hz : U.value p = 0
  · simp only [hz, map_zero]
    exact le_rfl
  · exact (g.pos p _ hz).le

set_option backward.isDefEq.respectTransparency false in
/-- The true metric integral and compact supnorm prove the actual smooth multiplication bound. -/
theorem multiplyField_norm_le (f : scalarAlgebra (E := E) (M := M)) (U : MetricField g e) :
    ‖multiplyField g e f U‖ ≤ ‖(f : C(M, ℝ))‖ * ‖U‖ := by
  have hsq : ‖multiplyField g e f U‖ ^ 2 ≤ ‖(f : C(M, ℝ))‖ ^ 2 * ‖U‖ ^ 2 := by
    rw [field_norm_sq, field_norm_sq, ← integral_const_mul]
    apply integral_mono (metricPairing_integrable g e (multiplyField g e f U).value
      (multiplyField g e f U).value)
      ((metricPairing_integrable g e U.value U.value).const_mul _)
    intro p
    change g.inner p ((f : M → ℝ) p • U.value p) ((f : M → ℝ) p • U.value p) ≤ _
    have hb : |(f : M → ℝ) p| ≤ ‖(f : C(M, ℝ))‖ := by
      simpa only [Real.norm_eq_abs] using (f : C(M, ℝ)).norm_coe_le_norm p
    have hs : ((f : M → ℝ) p) ^ 2 ≤ ‖(f : C(M, ℝ))‖ ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg ((f : M → ℝ) p)) (norm_nonneg (f : C(M, ℝ)))).mpr hb
    simp only [map_smul, smul_apply, smul_eq_mul]
    calc
      (f : M → ℝ) p * ((f : M → ℝ) p * g.inner p (U.value p) (U.value p)) =
          ((f : M → ℝ) p) ^ 2 * g.inner p (U.value p) (U.value p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (metric_diag_nonneg g e U p)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [mul_pow] using hsq

set_option backward.isDefEq.respectTransparency false in
private def multiplyFieldLinear (f : scalarAlgebra (E := E) (M := M)) :
    MetricField g e →ₗ[ℝ] MetricField g e where
  toFun := multiplyField g e f
  map_add' U V := by
    apply MetricField.ext
    ext p
    change (f : M → ℝ) p • (U.value p + V.value p) =
      (f : M → ℝ) p • U.value p + (f : M → ℝ) p • V.value p
    exact smul_add _ _ _
  map_smul' c U := by
    apply MetricField.ext
    ext p
    change (f : M → ℝ) p • (c • U.value p) = c • ((f : M → ℝ) p • U.value p)
    exact smul_comm _ _ _

set_option backward.isDefEq.respectTransparency false in
private def imageMultiply (f : scalarAlgebra (E := E) (M := M)) :
    MetricField g e →ₗ[ℝ] FieldHilbert g e := by
  let A : MetricField g e →ₗ[ℝ] MetricField g e := multiplyFieldLinear (E := E) (M := M) g e f
  let B : MetricField g e →ₗ[ℝ] FieldHilbert g e :=
    (fieldInclusion (E := E) (M := M) g e).toLinearMap
  exact B.comp A

private theorem imageMultiply_bound (f : scalarAlgebra (E := E) (M := M)) (U : MetricField g e) :
    ‖imageMultiply g e f U‖ ≤ ‖(f : C(M, ℝ))‖ * ‖fieldInclusion g e U‖ := by
  change ‖fieldInclusion g e (multiplyField g e f U)‖ ≤ _
  rw [fieldInclusion_norm, fieldInclusion_norm]
  exact multiplyField_norm_le g e f U

set_option backward.isDefEq.respectTransparency false in
/-- The actual norm-controlled extension through the true zero quotient and completion. -/
def smoothMultiplier (f : scalarAlgebra (E := E) (M := M)) :
    FieldHilbert g e →L[ℝ] FieldHilbert g e :=
  (imageMultiply g e f).extendOfNorm (fieldInclusion g e).toLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- The constructed multiplier has the literal actual smooth-field readout. -/
theorem smoothMultiplier_fieldInclusion (f : scalarAlgebra (E := E) (M := M)) (U : MetricField g e) :
    smoothMultiplier g e f (fieldInclusion g e U) = fieldInclusion g e (multiplyField g e f U) := by
  exact LinearMap.extendOfNorm_eq (fieldInclusion_denseRange g e)
    ⟨‖(f : C(M, ℝ))‖, imageMultiply_bound g e f⟩ U

/-- The actual continuous supnorm controls multiplication on the WHOLE field Hilbert space. -/
theorem smoothMultiplier_norm_le (f : scalarAlgebra (E := E) (M := M)) (V : FieldHilbert g e) :
    ‖smoothMultiplier g e f V‖ ≤ ‖(f : C(M, ℝ))‖ * ‖V‖ :=
  LinearMap.norm_extendOfNorm_apply_le (fieldInclusion_denseRange g e) ‖(f : C(M, ℝ))‖
    (imageMultiply_bound g e f) V

set_option backward.isDefEq.respectTransparency false in
/-- The resulting operator norm obeys the same actual sharp supnorm bound. -/
theorem norm_smoothMultiplier_le (f : scalarAlgebra (E := E) (M := M)) :
    ‖(smoothMultiplier (E := E) (M := M) g e f : FieldHilbert g e →L[ℝ] FieldHilbert g e)‖ ≤
      ‖(f : C(M, ℝ))‖ := by
  let A : FieldHilbert g e →L[ℝ] FieldHilbert g e := smoothMultiplier (E := E) (M := M) g e f
  change ‖A‖ ≤ ‖(f : C(M, ℝ))‖
  exact A.opNorm_le_bound (norm_nonneg _) (smoothMultiplier_norm_le g e f)

set_option backward.isDefEq.respectTransparency false in
/-- Literal multiplication by one and actual dense image prove the operator unit law. -/
theorem smoothMultiplier_one : smoothMultiplier g e (1 : scalarAlgebra (E := E) (M := M)) =
    ContinuousLinearMap.id ℝ (FieldHilbert g e) := by
  apply ContinuousLinearMap.ext
  intro V
  change smoothMultiplier g e 1 V = V
  refine (fieldInclusion_denseRange g e).induction_on V
    (isClosed_eq (smoothMultiplier g e 1).continuous continuous_id) ?_
  intro U
  rw [smoothMultiplier_fieldInclusion]
  apply congrArg (fieldInclusion g e)
  apply MetricField.ext
  ext p
  change (1 : ℝ) • U.value p = U.value p
  exact one_smul ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- Genuine pointwise scalar multiplication and actual density give the composition law. -/
theorem smoothMultiplier_mul (f h : scalarAlgebra (E := E) (M := M)) :
    smoothMultiplier g e (f * h) = (smoothMultiplier g e f).comp (smoothMultiplier g e h) := by
  apply ContinuousLinearMap.ext
  intro V
  change smoothMultiplier g e (f * h) V = smoothMultiplier g e f (smoothMultiplier g e h V)
  refine (fieldInclusion_denseRange g e).induction_on V
    (isClosed_eq (smoothMultiplier g e (f * h)).continuous
      ((smoothMultiplier g e f).continuous.comp (smoothMultiplier g e h).continuous)) ?_
  intro U
  rw [smoothMultiplier_fieldInclusion, smoothMultiplier_fieldInclusion, smoothMultiplier_fieldInclusion]
  apply congrArg (fieldInclusion g e)
  apply MetricField.ext
  ext p
  change ((f : M → ℝ) p * (h : M → ℝ) p) • U.value p =
    (f : M → ℝ) p • ((h : M → ℝ) p • U.value p)
  exact mul_smul _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Actual metric bilinearity and actual two-variable density prove real inner symmetry. -/
theorem smoothMultiplier_inner (f : scalarAlgebra (E := E) (M := M)) (V W : FieldHilbert g e) :
    inner ℝ (smoothMultiplier g e f V) W = inner ℝ V (smoothMultiplier g e f W) := by
  refine (fieldInclusion_denseRange g e).induction_on₂ ?_ ?_ V W
  · exact isClosed_eq
      (((smoothMultiplier g e f).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((smoothMultiplier g e f).continuous.comp continuous_snd))
  · intro U Z
    rw [smoothMultiplier_fieldInclusion, smoothMultiplier_fieldInclusion,
      fieldInclusion_inner, fieldInclusion_inner]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    change g.inner p ((f : M → ℝ) p • U.value p) (Z.value p) =
      g.inner p (U.value p) ((f : M → ℝ) p • Z.value p)
    simp only [map_smul, smul_apply, smul_eq_mul]

end NumStability.Geometry.Manifold.RiemannianSmoothFieldMultiplier
