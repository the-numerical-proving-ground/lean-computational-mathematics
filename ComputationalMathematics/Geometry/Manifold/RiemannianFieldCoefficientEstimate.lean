import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothFieldMultiplier
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Actual L2 coefficient estimates on genuine smooth metric fields

The actual smooth metric norm of a genuine
smooth tangent field is bounded on the compact manifold. The literal smooth
multiplier readout and actual scalar L2 integral identity then bound the field
action difference by the scalar coefficient L2 distance. This derives Cauchy
and common-limit comparison on every genuine smooth field, without assuming a
coefficient action, metric bound or approximation profile.

These are concrete estimates for the later bounded measurable multiplier
producer. No measurable multiplier, exact nonlinear chain, Fisher or graph-core
claim is made here. The original metric, normalized volume and all existing
norms remain unchanged, including zero-dimensional models.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianFieldCoefficientEstimate

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianSmoothFieldHilbert RiemannianSmoothFieldMultiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

omit [FiniteDimensional ℝ E] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [Fintype ι] [DecidableEq ι] in
/-- Actual compact smoothness supplies a concrete finite bound on each genuine field's metric square. -/
theorem exists_metric_square_bound (U : MetricField g e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : M, g.inner p (U.value p) (U.value p) ≤ K ^ 2 := by
  have hc := (metricPairing_contMDiff g U.value U.value).continuous
  obtain ⟨B, hB⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hc
  refine ⟨max B 1, le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _), ?_⟩
  intro p
  have hp : g.inner p (U.value p) (U.value p) ≤ max B 1 := by
    apply (le_abs_self _).trans
    apply le_trans _ (le_max_left _ _)
    simpa only [Real.norm_eq_abs] using hB p
  have hK : 1 ≤ max B 1 := le_max_right _ _
  nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- The actual field action difference has the literal weighted scalar-square integral. -/
theorem smoothMultiplier_difference_norm_sq (f h : scalarAlgebra (E := E) (M := M))
    (U : MetricField g e) :
    ‖smoothMultiplier g e f (fieldInclusion g e U) -
      smoothMultiplier g e h (fieldInclusion g e U)‖ ^ 2 =
      ∫ p, ((f : M → ℝ) p - (h : M → ℝ) p) ^ 2 *
        g.inner p (U.value p) (U.value p) ∂normalizedChartVolume g e := by
  have he : multiplyField g e (f - h) U = multiplyField g e f U - multiplyField g e h U := by
    apply MetricField.ext
    ext p
    change ((f : M → ℝ) p - (h : M → ℝ) p) • U.value p =
      (f : M → ℝ) p • U.value p - (h : M → ℝ) p • U.value p
    exact sub_smul _ _ _
  rw [smoothMultiplier_fieldInclusion, smoothMultiplier_fieldInclusion, ← map_sub, ← he,
    fieldInclusion_norm_sq]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change g.inner p (((f : M → ℝ) p - (h : M → ℝ) p) • U.value p)
    (((f : M → ℝ) p - (h : M → ℝ) p) • U.value p) = _
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A derived compact-field constant bounds actual action differences by the actual scalar L2 distance. -/
theorem smoothMultiplier_difference_l2_bound (U : MetricField g e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f h : scalarAlgebra (E := E) (M := M),
      ‖smoothMultiplier g e f (fieldInclusion g e U) -
        smoothMultiplier g e h (fieldInclusion g e U)‖ ≤
          K * ‖smoothInclusion g e f - smoothInclusion g e h‖ := by
  obtain ⟨K, hK, hpointBound⟩ := exists_metric_square_bound g e U
  refine ⟨K, hK, ?_⟩
  intro f h
  have hpoint : (fun p : M => g.inner p ((multiplyField g e (f - h) U).value p)
      ((multiplyField g e (f - h) U).value p)) =
      (fun p => ((f : M → ℝ) p - (h : M → ℝ) p) ^ 2 *
        g.inner p (U.value p) (U.value p)) := by
    funext p
    change g.inner p (((f : M → ℝ) p - (h : M → ℝ) p) • U.value p)
      (((f : M → ℝ) p - (h : M → ℝ) p) • U.value p) = _
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hleft := metricPairing_integrable g e (multiplyField g e (f - h) U).value
    (multiplyField g e (f - h) U).value
  rw [hpoint] at hleft
  have hsquare : Integrable (fun p : M => ((f : M → ℝ) p - (h : M → ℝ) p) ^ 2)
      (normalizedChartVolume g e) :=
    (((f : C(M, ℝ)).continuous.sub (h : C(M, ℝ)).continuous).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hscalar : ‖smoothInclusion g e f - smoothInclusion g e h‖ ^ 2 =
      ∫ p, ((f : M → ℝ) p - (h : M → ℝ) p) ^ 2 ∂normalizedChartVolume g e := by
    rw [← map_sub, ← real_inner_self_eq_norm_sq, inner_smoothInclusion]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    change ((f : M → ℝ) p - (h : M → ℝ) p) *
      ((f : M → ℝ) p - (h : M → ℝ) p) = ((f : M → ℝ) p - (h : M → ℝ) p) ^ 2
    ring
  have hsq : ‖smoothMultiplier g e f (fieldInclusion g e U) -
      smoothMultiplier g e h (fieldInclusion g e U)‖ ^ 2 ≤
      K ^ 2 * ‖smoothInclusion g e f - smoothInclusion g e h‖ ^ 2 := by
    rw [smoothMultiplier_difference_norm_sq]
    calc
      _ ≤ ∫ p, K ^ 2 * ((f : M → ℝ) p - (h : M → ℝ) p) ^ 2 ∂normalizedChartVolume g e := by
        apply integral_mono hleft (hsquare.const_mul (K ^ 2))
        intro p
        exact (mul_le_mul_of_nonneg_left (hpointBound p)
          (sq_nonneg ((f : M → ℝ) p - (h : M → ℝ) p))).trans_eq (mul_comm _ _)
      _ = _ := by rw [integral_const_mul, ← hscalar]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  simpa only [mul_pow] using hsq

set_option backward.isDefEq.respectTransparency false in
/-- Actual scalar-L2 Cauchy control implies genuine field-action Cauchy control on each smooth field. -/
theorem smoothMultiplier_smoothField_cauchy (f : ℕ → scalarAlgebra (E := E) (M := M))
    (hf : CauchySeq (fun n => smoothInclusion g e (f n))) (U : MetricField g e) :
    CauchySeq (fun n => smoothMultiplier g e (f n) (fieldInclusion g e U)) := by
  obtain ⟨K, hK, hbound⟩ := smoothMultiplier_difference_l2_bound g e U
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hK1 : 0 < K + 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / (K + 1)) (div_pos hε hK1)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hd : ‖smoothInclusion g e (f m) - smoothInclusion g e (f n)‖ < ε / (K + 1) := by
    simpa only [dist_eq_norm] using hN m hm n hn
  have hd' := (lt_div_iff₀ hK1).mp hd
  have hb := hbound (f m) (f n)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (smoothInclusion g e (f m) - smoothInclusion g e (f n))]

set_option backward.isDefEq.respectTransparency false in
/-- Two actual smooth coefficient sequences with the SAME scalar L2 limit have vanishing action difference on each smooth field. -/
theorem smoothMultiplier_smoothField_difference_tendsto
    (f h : ℕ → scalarAlgebra (E := E) (M := M)) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hf : Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 u))
    (hh : Tendsto (fun n => smoothInclusion g e (h n)) atTop (𝓝 u)) (U : MetricField g e) :
    Tendsto (fun n => smoothMultiplier g e (f n) (fieldInclusion g e U) -
      smoothMultiplier g e (h n) (fieldInclusion g e U)) atTop (𝓝 0) := by
  obtain ⟨K, _hK, hbound⟩ := smoothMultiplier_difference_l2_bound g e U
  have hd : Tendsto (fun n => ‖smoothInclusion g e (f n) - smoothInclusion g e (h n)‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hf.sub hh).norm
  apply squeeze_zero_norm (fun n => hbound (f n) (h n))
  simpa only [mul_zero] using hd.const_mul K

end NumStability.Geometry.Manifold.RiemannianFieldCoefficientEstimate
