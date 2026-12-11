import ComputationalMathematics.Geometry.Manifold.RiemannianBoundedSmoothApproximation
import ComputationalMathematics.Geometry.Manifold.RiemannianFieldCoefficientEstimate
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Actual bounded measurable scalar multiplication on the metric field Hilbert space

For an actual bounded scalar L2 class, the
proved bounded smooth approximation theorem CHOOSES the genuine smooth
coefficients internally. The proved actual L2 coefficient estimate makes their
actions Cauchy on each genuine smooth field. Completeness constructs those
limits; uniqueness proves linearity and the actual uniform coefficient bound
gives the core operator bound. Genuine norm-controlled extension through the
actual dense field inclusion constructs the action on the SAME field Hilbert
space. Actual equicontinuity and density prove strong convergence on ALL fields,
which gives real inner symmetry, independence of the chosen scalar bound, and
agreement with every existing smooth multiplier.

No approximation sequence, multiplier, action law, core limit or convergence
profile is supplied to the actual constructor. Original norms/actions/measure
are unchanged, including zero-dimensional models and C=0. Bounded coefficient
addition/product algebra, nonlinear gradient chains, Fisher identification and
graph-core/curvature extension remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianBoundedFieldMultiplier

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianVolumeGluing
open RiemannianSmoothFieldHilbert RiemannianSmoothFieldMultiplier
open RiemannianBoundedSmoothApproximation RiemannianFieldCoefficientEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- An actual sequence chosen from the PROVED uniformly bounded smooth approximation producer. -/
def coefficientApproximation (C : ℝ) (hC : 0 ≤ C) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) :
    ℕ → scalarAlgebra (E := E) (M := M) :=
  Classical.choose (exists_bounded_smooth_approximation g e C hC u hu)

/-- The chosen actual smooth coefficients have the SAME bound at EVERY point. -/
theorem coefficientApproximation_bound (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (n : ℕ) (p : M) :
    |(coefficientApproximation g e C hC u hu n : M → ℝ) p| ≤ C :=
  (Classical.choose_spec (exists_bounded_smooth_approximation g e C hC u hu)).1 n p

/-- Actual normalized smooth density and the concrete clip prove L2 convergence of the chosen coefficients. -/
theorem coefficientApproximation_tendsto (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) :
    Tendsto (fun n => smoothInclusion g e (coefficientApproximation g e C hC u hu n))
      atTop (𝓝 u) :=
  (Classical.choose_spec (exists_bounded_smooth_approximation g e C hC u hu)).2

private theorem coefficientApproximation_norm_le (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (n : ℕ) :
    ‖(coefficientApproximation g e C hC u hu n : C(M, ℝ))‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).mpr
  intro p
  simpa only [Real.norm_eq_abs] using coefficientApproximation_bound g e C hC u hu n p

private theorem exists_coreLimit (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (U : MetricField g e) :
    ∃ V : FieldHilbert g e,
      Tendsto (fun n => smoothMultiplier g e (coefficientApproximation g e C hC u hu n)
        (fieldInclusion g e U)) atTop (𝓝 V) :=
  cauchySeq_tendsto_of_complete (smoothMultiplier_smoothField_cauchy g e
    (coefficientApproximation g e C hC u hu)
    (coefficientApproximation_tendsto g e C hC u hu).cauchySeq U)

private def coreLimit (C : ℝ) (hC : 0 ≤ C) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (U : MetricField g e) : FieldHilbert g e :=
  Classical.choose (exists_coreLimit g e C hC u hu U)

private theorem coreLimit_tendsto (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (U : MetricField g e) :
    Tendsto (fun n => smoothMultiplier g e (coefficientApproximation g e C hC u hu n)
      (fieldInclusion g e U)) atTop (𝓝 (coreLimit g e C hC u hu U)) :=
  Classical.choose_spec (exists_coreLimit g e C hC u hu U)

set_option backward.isDefEq.respectTransparency false in
private def coreActionLinear (C : ℝ) (hC : 0 ≤ C) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) :
    MetricField g e →ₗ[ℝ] FieldHilbert g e where
  toFun := coreLimit g e C hC u hu
  map_add' U V := by
    have hU := coreLimit_tendsto g e C hC u hu U
    have hV := coreLimit_tendsto g e C hC u hu V
    have he : ∀ n, smoothMultiplier g e (coefficientApproximation g e C hC u hu n)
        (fieldInclusion g e (U + V)) =
        smoothMultiplier g e (coefficientApproximation g e C hC u hu n) (fieldInclusion g e U) +
        smoothMultiplier g e (coefficientApproximation g e C hC u hu n) (fieldInclusion g e V) := by
      intro n
      rw [map_add, map_add]
    exact tendsto_nhds_unique (coreLimit_tendsto g e C hC u hu (U + V))
      ((hU.add hV).congr' (Eventually.of_forall fun n => (he n).symm))
  map_smul' c U := by
    have hU := (coreLimit_tendsto g e C hC u hu U).const_smul c
    have he : ∀ n, smoothMultiplier g e (coefficientApproximation g e C hC u hu n)
        (fieldInclusion g e (c • U)) =
        c • smoothMultiplier g e (coefficientApproximation g e C hC u hu n) (fieldInclusion g e U) := by
      intro n
      rw [map_smul, map_smul]
    exact tendsto_nhds_unique (coreLimit_tendsto g e C hC u hu (c • U))
      (hU.congr' (Eventually.of_forall fun n => (he n).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem coreAction_bound (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (U : MetricField g e) :
    ‖coreActionLinear g e C hC u hu U‖ ≤ C * ‖fieldInclusion g e U‖ := by
  apply le_of_tendsto (coreLimit_tendsto g e C hC u hu U).norm
  apply Eventually.of_forall
  intro n
  exact (smoothMultiplier_norm_le g e (coefficientApproximation g e C hC u hu n)
    (fieldInclusion g e U)).trans
      (mul_le_mul_of_nonneg_right (coefficientApproximation_norm_le g e C hC u hu n) (norm_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- The actual bounded measurable action, constructed from genuine internal smooth approximants and core limits. -/
def boundedMultiplier (C : ℝ) (hC : 0 ≤ C) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) :
    FieldHilbert g e →L[ℝ] FieldHilbert g e :=
  (coreActionLinear g e C hC u hu).extendOfNorm (fieldInclusion g e).toLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem boundedMultiplier_core_readout (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (U : MetricField g e) :
    boundedMultiplier g e C hC u hu (fieldInclusion g e U) = coreLimit g e C hC u hu U := by
  exact LinearMap.extendOfNorm_eq (fieldInclusion_denseRange g e)
    ⟨C, coreAction_bound g e C hC u hu⟩ U

set_option backward.isDefEq.respectTransparency false in
/-- The actual coefficient bound controls the constructed action on EVERY field-Hilbert vector. -/
theorem boundedMultiplier_norm_le (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (V : FieldHilbert g e) :
    ‖boundedMultiplier g e C hC u hu V‖ ≤ C * ‖V‖ :=
  LinearMap.norm_extendOfNorm_apply_le (fieldInclusion_denseRange g e) C
    (coreAction_bound g e C hC u hu) V

/-- The internally constructed smooth coefficients converge to the actual action on each genuine smooth field. -/
theorem boundedMultiplier_core_tendsto (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (U : MetricField g e) :
    Tendsto (fun n => smoothMultiplier g e (coefficientApproximation g e C hC u hu n)
      (fieldInclusion g e U)) atTop
        (𝓝 (boundedMultiplier g e C hC u hu (fieldInclusion g e U))) := by
  rw [boundedMultiplier_core_readout]
  exact coreLimit_tendsto g e C hC u hu U

set_option backward.isDefEq.respectTransparency false in
private theorem core_tendsto_of_smooth_l2_tendsto (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C)
    (f : ℕ → scalarAlgebra (E := E) (M := M))
    (hf : Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 u)) (U : MetricField g e) :
    Tendsto (fun n => smoothMultiplier g e (f n) (fieldInclusion g e U)) atTop
      (𝓝 (boundedMultiplier g e C hC u hu (fieldInclusion g e U))) := by
  have hd := smoothMultiplier_smoothField_difference_tendsto g e f
    (coefficientApproximation g e C hC u hu) u hf (coefficientApproximation_tendsto g e C hC u hu) U
  have hc := boundedMultiplier_core_tendsto g e C hC u hu U
  simpa only [sub_add_cancel, zero_add] using hd.add hc

set_option backward.isDefEq.respectTransparency false in
private theorem strong_tendsto_of_bounded_smooth_approximation (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C)
    (B : ℝ) (hB : 0 ≤ B) (f : ℕ → scalarAlgebra (E := E) (M := M))
    (hfb : ∀ n p, |(f n : M → ℝ) p| ≤ B)
    (hf : Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 u)) (V : FieldHilbert g e) :
    Tendsto (fun n => smoothMultiplier g e (f n) V) atTop
      (𝓝 (boundedMultiplier g e C hC u hu V)) := by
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
    (heq.isClosed_setOfPred_tendsto (boundedMultiplier g e C hC u hu).continuous)
    (core_tendsto_of_smooth_l2_tendsto g e C hC u hu f hf) V

set_option backward.isDefEq.respectTransparency false in
/-- Genuine uniform bounds, equicontinuity and dense smooth fields give strong convergence on ALL fields. -/
theorem boundedMultiplier_tendsto (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (V : FieldHilbert g e) :
    Tendsto (fun n => smoothMultiplier g e (coefficientApproximation g e C hC u hu n) V)
      atTop (𝓝 (boundedMultiplier g e C hC u hu V)) :=
  strong_tendsto_of_bounded_smooth_approximation g e C hC u hu C hC
    (coefficientApproximation g e C hC u hu) (coefficientApproximation_bound g e C hC u hu)
    (coefficientApproximation_tendsto g e C hC u hu) V

set_option backward.isDefEq.respectTransparency false in
/-- Actual strong convergence passes genuine smooth metric inner-symmetry to the constructed action. -/
theorem boundedMultiplier_inner (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) (V W : FieldHilbert g e) :
    inner ℝ (boundedMultiplier g e C hC u hu V) W =
      inner ℝ V (boundedMultiplier g e C hC u hu W) := by
  have hl : Tendsto (fun n => inner ℝ
      (smoothMultiplier g e (coefficientApproximation g e C hC u hu n) V) W) atTop
      (𝓝 (inner ℝ (boundedMultiplier g e C hC u hu V) W)) :=
    (boundedMultiplier_tendsto g e C hC u hu V).inner tendsto_const_nhds
  have hr : Tendsto (fun n => inner ℝ V
      (smoothMultiplier g e (coefficientApproximation g e C hC u hu n) W)) atTop
      (𝓝 (inner ℝ V (boundedMultiplier g e C hC u hu W))) :=
    tendsto_const_nhds.inner (boundedMultiplier_tendsto g e C hC u hu W)
  have he : ∀ n, inner ℝ (smoothMultiplier g e (coefficientApproximation g e C hC u hu n) V) W =
      inner ℝ V (smoothMultiplier g e (coefficientApproximation g e C hC u hu n) W) :=
    fun n => smoothMultiplier_inner g e _ V W
  exact tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun n => (he n).symm))

set_option backward.isDefEq.respectTransparency false in
/-- The actual multiplier depends only on the scalar L2 class, not the chosen numerical bound or resulting approximants. -/
theorem boundedMultiplier_eq_of_bound (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (huC : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C)
    (huD : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ D) :
    boundedMultiplier g e C hC u huC = boundedMultiplier g e D hD u huD := by
  apply ContinuousLinearMap.ext
  intro V
  have hlimC := strong_tendsto_of_bounded_smooth_approximation g e C hC u huC D hD
    (coefficientApproximation g e D hD u huD) (coefficientApproximation_bound g e D hD u huD)
    (coefficientApproximation_tendsto g e D hD u huD) V
  exact tendsto_nhds_unique hlimC (boundedMultiplier_tendsto g e D hD u huD V)

set_option backward.isDefEq.respectTransparency false in
/-- On every actual smooth scalar class, the constructed measurable action agrees with the existing literal smooth action. -/
theorem boundedMultiplier_on_smooth (C : ℝ) (hC : 0 ≤ C)
    (f : scalarAlgebra (E := E) (M := M))
    (hf : ∀ᵐ p ∂normalizedChartVolume g e, |smoothInclusion g e f p| ≤ C) :
    boundedMultiplier g e C hC (smoothInclusion g e f) hf = smoothMultiplier g e f := by
  apply ContinuousLinearMap.ext
  intro V
  have hb : ∀ n p, |((fun _ : ℕ => f) n : M → ℝ) p| ≤ ‖(f : C(M, ℝ))‖ := by
    intro n p
    simpa only [Real.norm_eq_abs] using (f : C(M, ℝ)).norm_coe_le_norm p
  have hlim := strong_tendsto_of_bounded_smooth_approximation g e C hC (smoothInclusion g e f) hf
    ‖(f : C(M, ℝ))‖ (norm_nonneg _) (fun _ : ℕ => f) hb tendsto_const_nhds V
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end NumStability.Geometry.Manifold.RiemannianBoundedFieldMultiplier
