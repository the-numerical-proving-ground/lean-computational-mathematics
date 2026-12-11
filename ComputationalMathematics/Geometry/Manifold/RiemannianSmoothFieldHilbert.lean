import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyPositivePart
import ComputationalMathematics.Geometry.Manifold.FiniteModelLaplacianCalculus
import ComputationalMathematics.Analysis.Geometry.SmoothConnection
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The actual metric Hilbert completion of genuine smooth tangent fields

On a NEW tagged carrier of genuine smooth
tangent fields, the actual integrated g pairing is finite, symmetric and
positive semidefinite. Mathlib's existing seminormed inner-product core,
zero-norm separation quotient and Hilbert completion construct the field space.
No norm on the original model, tangent bundle, smooth functions, L2 or energy
space is changed. No field integrability or positive-form profile is supplied.

The genuine smooth gradient maps into this space. Its squared norm equals the actual smooth Dirichlet energy. Its norm is bounded
by the original energy-vector norm, and its image is independent of the actual
smooth L2 representative. Extension from the
energy core, bounded multipliers and exact nonlinear chain calculus are
separate subsequent steps. No Fisher or Gamma2 identity is claimed here.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianSmoothFieldHilbert

open NumStability.Analysis.Geometry
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyHilbert RiemannianEnergyPositivePart RiemannianLaplacianL2
open FiniteModelRiemannianGradient FiniteModelLaplacianCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth bundle application proves genuine smoothness of the scalar metric pairing. -/
theorem metricPairing_contMDiff (U V : SmoothTangentField (𝓘(ℝ, E)) M) :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun p => g.inner p (U p) (V p)) := by
  intro p
  have h := (g.contMDiff p).clm_bundle_apply₂ (U.contMDiff p) (V.contMDiff p)
  simp only [contMDiffAt_totalSpace_iff] at h
  exact h.2

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

omit [T2Space M] in
/-- Compactness and actual smoothness derive integrability against the SAME normalized metric volume. -/
theorem metricPairing_integrable (U V : SmoothTangentField (𝓘(ℝ, E)) M) :
    Integrable (fun p => g.inner p (U p) (V p)) (normalizedChartVolume g e) :=
  (metricPairing_contMDiff g U V).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- Actual positive definiteness gives the required semidefinite integrated pairing, including zero fields. -/
theorem metricPairing_nonneg (U : SmoothTangentField (𝓘(ℝ, E)) M) :
    0 ≤ ∫ p, g.inner p (U p) (U p) ∂normalizedChartVolume g e := by
  apply integral_nonneg
  intro p
  by_cases hz : U p = 0
  · simp only [hz, map_zero]
    change (0 : ℝ) ≤ 0
    exact le_rfl
  · exact (g.pos p _ hz).le

/-- A NEW tagged field carrier, kept separate from the original smooth-section carrier and all old norms. -/
@[ext] structure MetricField
    (metric : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
      (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (basis : Module.Basis ι ℝ E) where
  /-- The underlying smooth tangent vector field. -/
  value : SmoothTangentField (𝓘(ℝ, E)) M

private def fieldValueEquiv : MetricField g e ≃ SmoothTangentField (𝓘(ℝ, E)) M where
  toFun := MetricField.value
  invFun := MetricField.mk
  left_inv U := by cases U; rfl
  right_inv _ := rfl

instance fieldAddCommGroup : AddCommGroup (MetricField g e) := (fieldValueEquiv g e).addCommGroup
instance fieldModule : Module ℝ (MetricField g e) := AddEquiv.module ℝ (fieldValueEquiv g e).addEquiv

private def fieldValueLinearEquiv : MetricField g e ≃ₗ[ℝ] SmoothTangentField (𝓘(ℝ, E)) M :=
  AddEquiv.linearEquiv ℝ (fieldValueEquiv g e).addEquiv

set_option backward.isDefEq.respectTransparency false in
/-- Every field of the actual semidefinite core is proved from the same metric and volume. -/
@[instance_reducible]
def fieldCore : _root_.PreInnerProductSpace.Core ℝ (MetricField g e) where
  inner U V := ∫ p, g.inner p (U.value p) (V.value p) ∂normalizedChartVolume g e
  conj_inner_symm U V := by
    change (∫ p, g.inner p (V.value p) (U.value p) ∂normalizedChartVolume g e) = _
    exact integral_congr_ae (Eventually.of_forall fun p => g.symm p _ _)
  re_inner_nonneg U := metricPairing_nonneg g e U.value
  add_left U V W := by
    change (∫ p, g.inner p (U.value p + V.value p) (W.value p) ∂normalizedChartVolume g e) = _
    simp only [map_add, add_apply]
    exact integral_add (metricPairing_integrable g e U.value W.value)
      (metricPairing_integrable g e V.value W.value)
  smul_left U V c := by
    change (∫ p, g.inner p (c • U.value p) (V.value p) ∂normalizedChartVolume g e) = c * _
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact integral_const_mul c _

instance fieldPreInnerCore : _root_.PreInnerProductSpace.Core ℝ (MetricField g e) := fieldCore g e
instance fieldSeminormedGroup : SeminormedAddCommGroup (MetricField g e) :=
  _root_.InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := MetricField g e)
instance fieldNormedSpace : NormedSpace ℝ (MetricField g e) :=
  _root_.InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ) (F := MetricField g e)
set_option backward.isDefEq.respectTransparency false in
instance fieldIsBoundedSMul : IsBoundedSMul ℝ (MetricField g e) :=
  IsBoundedSMul.of_norm_smul_le fun c U => (fieldNormedSpace g e).norm_smul_le c U

instance fieldContinuousConstSMul : ContinuousConstSMul ℝ (MetricField g e) where
  continuous_const_smul c := (lipschitzWith_smul c).continuous

instance fieldInnerProduct : InnerProductSpace ℝ (MetricField g e) :=
  _root_.InnerProductSpace.ofCore (fieldCore g e)

/-- The genuine quotient by the actual zero seminorm, using Mathlib's existing construction. -/
abbrev SeparatedField := SeparationQuotient (MetricField g e)

set_option backward.isDefEq.respectTransparency false in
instance separatedFieldIsBoundedSMul : IsBoundedSMul ℝ (SeparatedField g e) := by
  apply IsBoundedSMul.of_norm_smul_le
  intro c U
  refine Quotient.inductionOn U ?_
  intro V
  change ‖SeparationQuotient.mk (c • V)‖ ≤ ‖c‖ * ‖SeparationQuotient.mk V‖
  simpa only [SeparationQuotient.norm_mk] using (fieldNormedSpace g e).norm_smul_le c V

instance separatedFieldUniformContinuousConstSMul :
    UniformContinuousConstSMul ℝ (SeparatedField g e) :=
  IsBoundedSMul.toUniformContinuousConstSMul

/-- The actual Hilbert completion of the same zero-norm field quotient. -/
abbrev FieldHilbert := UniformSpace.Completion (SeparatedField g e)

/-- The actual quotient/completion map, with no supplied embedding. -/
def fieldInclusion : MetricField g e →L[ℝ] FieldHilbert g e :=
  (UniformSpace.Completion.toComplL : SeparatedField g e →L[ℝ] FieldHilbert g e).comp
    (SeparationQuotient.mkCLM ℝ (MetricField g e))

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- Quotient and completion preserve the literal integrated metric inner product. -/
theorem fieldInclusion_inner (U V : MetricField g e) :
    inner ℝ (fieldInclusion g e U) (fieldInclusion g e V) =
      ∫ p, g.inner p (U.value p) (V.value p) ∂normalizedChartVolume g e := by
  change inner ℝ ((SeparationQuotient.mk U : SeparatedField g e) : FieldHilbert g e)
    ((SeparationQuotient.mk V : SeparatedField g e) : FieldHilbert g e) = _
  rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]
  rfl

omit [T2Space M] in
/-- The NEW field-Hilbert norm squared is the actual integrated metric norm squared. -/
theorem fieldInclusion_norm_sq (U : MetricField g e) :
    ‖fieldInclusion g e U‖ ^ 2 =
      ∫ p, g.inner p (U.value p) (U.value p) ∂normalizedChartVolume g e := by
  rw [← real_inner_self_eq_norm_sq, fieldInclusion_inner]

omit [T2Space M] in
/-- Completeness is provided by the genuine existing Hilbert completion. -/
theorem fieldHilbert_complete : CompleteSpace (FieldHilbert g e) := inferInstance

set_option backward.isDefEq.respectTransparency false in
private def gradientFieldLinear : scalarAlgebra (E := E) (M := M) →ₗ[ℝ] MetricField g e where
  toFun f := ⟨⟨globalGradient g (f : M → ℝ), globalGradient_contMDiff g _ f.property⟩⟩
  map_add' f h := by
    apply MetricField.ext
    ext p
    change globalGradient g ((f : M → ℝ) + (h : M → ℝ)) p =
      globalGradient g (f : M → ℝ) p + globalGradient g (h : M → ℝ) p
    exact globalGradient_add g _ _ f.property h.property p
  map_smul' c f := by
    apply MetricField.ext
    ext p
    change globalGradient g (fun q => c * (f : M → ℝ) q) p = c • globalGradient g (f : M → ℝ) p
    exact globalGradient_const_mul g c _ f.property p

set_option backward.isDefEq.respectTransparency false in
/-- The genuine actual smooth gradient, mapped into the actual field quotient/completion. -/
def gradientImage : scalarAlgebra (E := E) (M := M) →ₗ[ℝ] FieldHilbert g e := by
  let A : scalarAlgebra (E := E) (M := M) →ₗ[ℝ] MetricField g e :=
    gradientFieldLinear (E := E) (M := M) g e
  let B : MetricField g e →ₗ[ℝ] FieldHilbert g e :=
    (fieldInclusion (E := E) (M := M) g e).toLinearMap
  exact B.comp A

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- Actual smooth gradient pairing is preserved, rather than postulated as a completed-gradient profile. -/
theorem gradientImage_inner (f h : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (gradientImage g e f) (gradientImage g e h) =
      ∫ p, g.inner p (globalGradient g (f : M → ℝ) p)
        (globalGradient g (h : M → ℝ) p) ∂normalizedChartVolume g e :=
  fieldInclusion_inner g e _ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual gradient-image norm squared equals the already constructed smooth Dirichlet energy. -/
theorem gradientImage_norm_sq (f : scalarAlgebra (E := E) (M := M)) :
    ‖gradientImage g e f‖ ^ 2 =
      dirichletEnergy g e ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) :
        energyHilbert g e) := by
  rw [← real_inner_self_eq_norm_sq, gradientImage_inner, dirichletEnergy_smooth]

set_option backward.isDefEq.respectTransparency false in
/-- The original energy norm genuinely bounds the actual smooth gradient, preparing its bounded extension. -/
theorem gradientImage_norm_le_energyVector (f : scalarAlgebra (E := E) (M := M)) :
    ‖gradientImage g e f‖ ≤ ‖smoothEnergyVector g e f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gradientImage_norm_sq]
  unfold dirichletEnergy
  rw [UniformSpace.Completion.norm_coe]
  exact sub_le_self _ (sq_nonneg _)

set_option backward.isDefEq.respectTransparency false in
/-- Equality of actual smooth L2 classes forces equality of their actual completed gradients. -/
theorem gradientImage_eq_of_smoothInclusion_eq
    (f h : scalarAlgebra (E := E) (M := M))
    (heq : smoothInclusion g e f = smoothInclusion g e h) :
    gradientImage g e f = gradientImage g e h := by
  have hz : smoothInclusion g e (f - h) = 0 := by rw [map_sub, heq, sub_self]
  have hzvec : smoothEnergyVector g e (f - h) = 0 := by
    apply EnergyVector.ext
    apply Subtype.ext
    exact hz
  have hn : ‖gradientImage g e (f - h)‖ ^ 2 = 0 := by
    rw [gradientImage_norm_sq, hzvec]
    have hzcomp : ((0 : EnergyVector (actualOperator g e)) : energyHilbert g e) = 0 :=
      (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ]
        energyHilbert g e).map_zero
    rw [hzcomp]
    simp [dirichletEnergy]
  have hzero : gradientImage g e (f - h) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (gradientImage g e (f - h))]
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

end NumStability.Geometry.Manifold.RiemannianSmoothFieldHilbert
