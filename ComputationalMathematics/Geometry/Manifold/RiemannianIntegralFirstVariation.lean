import ComputationalMathematics.Geometry.Manifold.RiemannianCoordinateVariations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Actual dominated integral first variation of Riemannian coordinate curves

The actual real kinetic energy H(position,velocity) is smooth on the actual
chart target times the original velocity space. Actual Q is globally Lipschitz,
so Q' is measurable and lies in a genuine compact original-norm ball. Treating
that measurable velocity as an auxiliary variable gives actual continuous H
and parameter derivative on a compact parameter-time-velocity tube. Their
uniform bounds are therefore derived, never assumed as domination profiles.
Actual differentiation under the time integral then gives the integral of the
literal first-variation density. The actual inverse-chart energy binding gives
the same derivative for the literal manifold energy integral. Every finite
index including empty, all compact time intervals and zero velocities remain
included. No norm/atlas is changed. Endpoint support, actual local minimality
and derivative-zero/weak EL are subsequent specializations, not premises here.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianIntegralFirstVariation

open BasisChartCoordinates BasisChartDifferentialTransport RiemannianCoordinateVariations
open RiemannianLipschitzCurveEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

private def kineticEnergy (e : Module.Basis ι ℝ E) (a : M)
    (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  p.2 ⬝ᵥ (basisCoordinateMetric g e a p.1 *ᵥ p.2)

set_option backward.isDefEq.respectTransparency false in
private theorem kineticEnergy_contDiffOn (e : Module.Basis ι ℝ E) (a : M) :
    ContDiffOn ℝ ∞ (kineticEnergy g e a) (basisChartTarget e a ×ˢ univ) := by
  have hentry (i j : ι) : ContDiffOn ℝ ∞
      (fun z => basisCoordinateMetric g e a z i j) (basisChartTarget e a) := by
    have hm := MetricChartDensity.metricChartGram_entry_contMDiffOn g e a i j
    have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
        (chartAt E a).symm (chartAt E a).target := contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
    have he : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
        (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
    exact (hm.comp (hi.comp he (fun z hz => hz))
      (fun z hz => (chartAt E a).map_target hz)).contDiffOn
  have hv (i : ι) : ContDiffOn ℝ ∞
      (fun p : (ι → ℝ) × (ι → ℝ) => p.2 i) (basisChartTarget e a ×ˢ univ) :=
    ((contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_snd).contDiffOn
  have hg (i j : ι) : ContDiffOn ℝ ∞
      (fun p : (ι → ℝ) × (ι → ℝ) => basisCoordinateMetric g e a p.1 i j)
        (basisChartTarget e a ×ˢ univ) :=
    (hentry i j).comp contDiffOn_fst (fun p hp => hp.1)
  have hs := ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) =>
    ContDiffOn.sum (fun j (_ : j ∈ Finset.univ) => ((hv i).mul (hg i j)).mul (hv j)))
  convert hs using 1
  funext p
  simp only [kineticEnergy, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Actual compact-tube domination derives BOTH actual first-density
integrability and the genuine derivative of the time integral. No domination
or integral-derivative identity is supplied as an assumption. -/
theorem variation_integral_hasDerivAt (e : Module.Basis ι ℝ E) (a : M)
    (Q φ : ℝ → (ι → ℝ)) (K : ℝ≥0) (hQ : LipschitzWith K Q) (hφ : ContDiff ℝ ∞ φ)
    (x : ι → ℝ) (δ l r : ℝ)
    (hBT : Metric.ball x δ ⊆ basisChartTarget e a)
    (hmap : MapsTo Q (Icc l r) (Metric.ball x δ)) :
    IntegrableOn (firstVariationDensity g e a Q φ) (Icc l r) ∧
      HasDerivAt (fun ε => ∫ t in Icc l r, variationEnergyIntegrand g e a Q φ ε t)
        (∫ t in Icc l r, firstVariationDensity g e a Q φ t) 0 := by
  let V := ι → ℝ
  let H := kineticEnergy g e a
  let S := basisChartTarget e a ×ˢ (univ : Set V)
  let μ := volume.restrict (Icc l r)
  have hH : ContDiffOn ℝ ∞ H S := kineticEnergy_contDiffOn g e a
  have hS : IsOpen S := (basisChartTarget_isOpen e a).prod isOpen_univ
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  obtain ⟨η, hη, hconf⟩ := exists_variation_ball_radius Q φ hQ.continuous hφ.continuous x δ l r hmap
  let b := η / 2
  have hb : 0 < b := half_pos hη
  let C : Set (ℝ × (ℝ × V)) := Metric.closedBall (0 : ℝ) b ×ˢ
    (Icc l r ×ˢ Metric.closedBall (0 : V) (K : ℝ))
  have hC : IsCompact C := (isCompact_closedBall (0 : ℝ) b).prod
    (isCompact_Icc.prod (isCompact_closedBall (0 : V) (K : ℝ)))
  let c : ℝ × (ℝ × V) → V × V := fun z =>
    (variation Q φ z.1 z.2.1, z.2.2 + z.1 • deriv φ z.2.1)
  let w : ℝ × (ℝ × V) → V × V := fun z => (φ z.2.1, deriv φ z.2.1)
  have hc : Continuous c :=
    ((hQ.continuous.comp (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul (hφ.continuous.comp (continuous_fst.comp continuous_snd)))).prodMk
      ((continuous_snd.comp continuous_snd).add
        (continuous_fst.smul (hφ'.comp (continuous_fst.comp continuous_snd))))
  have hw : Continuous w :=
    (hφ.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (hφ'.comp (continuous_fst.comp continuous_snd))
  have hsmall (ε : ℝ) (hε : ε ∈ Metric.closedBall (0 : ℝ) b) : |ε| < η := by
    have hh : |ε| ≤ b := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hε
    exact hh.trans_lt (by dsimp only [b]; linarith)
  have hmaps : MapsTo c C S := by
    intro z hz
    exact ⟨hBT (hconf z.1 (hsmall z.1 hz.1) hz.2.1), mem_univ _⟩
  have hIcont : ContinuousOn (fun z => H (c z)) C := hH.continuousOn.comp hc.continuousOn hmaps
  have hJcont : ContinuousOn (fun z => (fderiv ℝ H (c z)) (w z)) C :=
    ((hH.continuousOn_fderiv_of_isOpen hS (by simp)).comp hc.continuousOn hmaps).clm_apply
      hw.continuousOn
  obtain ⟨M₀, hM₀⟩ := hC.bddAbove_image hIcont.norm
  obtain ⟨M₁, hM₁⟩ := hC.bddAbove_image hJcont.norm
  let F : ℝ → ℝ → ℝ := fun ε t => H (variation Q φ ε t, deriv Q t + ε • deriv φ t)
  let J : ℝ → ℝ → ℝ := fun ε t =>
    (fderiv ℝ H (variation Q φ ε t, deriv Q t + ε • deriv φ t)) (φ t, deriv φ t)
  have hvbound (t : ℝ) : deriv Q t ∈ Metric.closedBall (0 : V) (K : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using norm_deriv_le_of_lipschitz hQ
  have hJbound : ∀ᵐ t ∂μ, ∀ ε ∈ Metric.closedBall (0 : ℝ) b, ‖J ε t‖ ≤ M₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε
    exact hM₁ ⟨(ε, t, deriv Q t), ⟨hε, ht, hvbound t⟩, rfl⟩
  have hF0bound : ∀ᵐ t ∂μ, ‖F 0 t‖ ≤ M₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hM₀ ⟨(0, t, deriv Q t), ⟨Metric.mem_closedBall_self hb.le, ht, hvbound t⟩, rfl⟩
  have hFmeas (ε : ℝ) (hε : ε ∈ Metric.closedBall (0 : ℝ) b) : AEStronglyMeasurable (F ε) μ := by
    have hvel (i : ι) : AEStronglyMeasurable (fun t => deriv Q t i + ε * deriv φ t i) μ :=
      (((measurable_pi_apply i).comp (measurable_deriv Q)).aestronglyMeasurable).add
        ((((continuous_apply i).comp hφ').aestronglyMeasurable).const_mul ε)
    have hpos : Continuous (variation Q φ ε) :=
      hQ.continuous.add (hφ.continuous.const_smul ε)
    have hentry (i j : ι) : AEStronglyMeasurable
        (fun t => basisCoordinateMetric g e a (variation Q φ ε t) i j) μ := by
      have hsmooth : ContDiffOn ℝ ∞ (fun z => basisCoordinateMetric g e a z i j)
          (basisChartTarget e a) := by
        have hm := MetricChartDensity.metricChartGram_entry_contMDiffOn g e a i j
        have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (chartAt E a).symm
            (chartAt E a).target := contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
        have he : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
            (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
        exact (hm.comp (hi.comp he (fun z hz => hz))
          (fun z hz => (chartAt E a).map_target hz)).contDiffOn
      exact (hsmooth.continuousOn.comp hpos.continuousOn
        (fun t ht => hBT (hconf ε (hsmall ε hε) ht))).aestronglyMeasurable measurableSet_Icc
    have hs := Finset.aestronglyMeasurable_sum Finset.univ (fun i _ =>
      Finset.aestronglyMeasurable_sum Finset.univ (fun j _ =>
        ((hvel i).mul (hentry i j)).mul (hvel j)))
    convert hs using 1
    funext t
    simp only [F, H, kineticEnergy, dotProduct, Matrix.mulVec, Finset.sum_apply, Pi.mul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hJ0meas : AEStronglyMeasurable (J 0) μ := by
    have hp : Measurable (fun t => (variation Q φ 0 t, deriv Q t + (0 : ℝ) • deriv φ t)) := by
      simpa only [variation, zero_smul, add_zero] using
        hQ.continuous.measurable.prodMk (measurable_deriv Q)
    have hd := (measurable_fderiv ℝ H).comp hp
    have hv : Measurable (fun t => (φ t, deriv φ t)) :=
      hφ.continuous.measurable.prodMk hφ'.measurable
    have happ : Continuous (fun p : ((V × V) →L[ℝ] ℝ) × (V × V) => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (happ.measurable.comp (hd.prodMk hv)).aestronglyMeasurable
  have hFD (ε t : ℝ) (hε : ε ∈ Metric.closedBall (0 : ℝ) b) (ht : t ∈ Icc l r) :
      HasDerivAt (fun ε => F ε t) (J ε t) ε := by
    have hposition : HasDerivAt (fun ε => variation Q φ ε t) (φ t) ε := by
      simpa only [variation, zero_add, one_smul] using!
        (hasDerivAt_const ε (Q t)).add ((hasDerivAt_id ε).smul_const (φ t))
    have hvelocity : HasDerivAt (fun ε => deriv Q t + ε • deriv φ t) (deriv φ t) ε := by
      simpa only [zero_add, one_smul] using!
        (hasDerivAt_const ε (deriv Q t)).add ((hasDerivAt_id ε).smul_const (deriv φ t))
    have hp : (variation Q φ ε t, deriv Q t + ε • deriv φ t) ∈ S :=
      ⟨hBT (hconf ε (hsmall ε hε) ht), mem_univ _⟩
    have hdiff := (hH _ hp).contDiffAt (hS.mem_nhds hp)
    simpa only [F, J, Function.comp_def] using
      (hdiff.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ε (hposition.prodMk hvelocity)
  have hF0int : Integrable (F 0) μ :=
    (continuousOn_const.integrableOn_Icc : IntegrableOn (fun _ : ℝ => M₀) (Icc l r)).mono'
      (hFmeas 0 (Metric.mem_closedBall_self hb.le)) hF0bound
  have hboundint : Integrable (fun _ : ℝ => M₁) μ := continuousOn_const.integrableOn_Icc
  have hFnear : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) μ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hb] with ε hε
    exact hFmeas ε hε
  have hDAE : ∀ᵐ t ∂μ, ∀ ε ∈ Metric.closedBall (0 : ℝ) b,
      HasDerivAt (fun ε => F ε t) (J ε t) ε := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε
    exact hFD ε t hε ht
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds (0 : ℝ) hb)
    hFnear hF0int hJ0meas hJbound hboundint hDAE
  have heq : J 0 =ᵐ[μ] firstVariationDensity g e a Q φ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hd := hFD 0 t (Metric.mem_closedBall_self hb.le) ht
    have hk := variationEnergyIntegrand_hasDerivAt g e a Q φ t (hBT (hmap ht))
    exact hd.unique hk
  refine ⟨hparam.1.congr heq, ?_⟩
  have hderiv := hparam.2.congr_deriv (integral_congr_ae heq)
  exact hderiv

set_option backward.isDefEq.respectTransparency false in
/-- The derivative above is also the derivative of the literal ACTUAL
manifold energy integral, using actual Rademacher and the true pointwise
inverse-chart binding, with no alternative energy profile. -/
theorem variation_actualEnergy_hasDerivAt (e : Module.Basis ι ℝ E) (a : M)
    (Q φ : ℝ → (ι → ℝ)) (K : ℝ≥0) (hQ : LipschitzWith K Q) (hφ : ContDiff ℝ ∞ φ)
    (x : ι → ℝ) (δ l r : ℝ)
    (hBT : Metric.ball x δ ⊆ basisChartTarget e a)
    (hmap : MapsTo Q (Icc l r) (Metric.ball x δ)) :
    IntegrableOn (firstVariationDensity g e a Q φ) (Icc l r) ∧
      HasDerivAt (fun ε => ∫ t in Icc l r,
        curveEnergyDensity g (basisInverseChart e a ∘ variation Q φ ε) t)
        (∫ t in Icc l r, firstVariationDensity g e a Q φ t) 0 := by
  obtain ⟨hi, hd⟩ := variation_integral_hasDerivAt g e a Q φ K hQ hφ x δ l r hBT hmap
  obtain ⟨η, hη, hconf⟩ := exists_variation_ball_radius Q φ hQ.continuous hφ.continuous x δ l r hmap
  have heq : (fun ε => ∫ t in Icc l r,
      curveEnergyDensity g (basisInverseChart e a ∘ variation Q φ ε) t) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε => ∫ t in Icc l r, variationEnergyIntegrand g e a Q φ ε t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with ε hε
    have hε' : |ε| < η := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hε
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hQ.ae_differentiableAt] with t ht hI
    exact (variationEnergyIntegrand_eq_actualEnergy g e a Q φ ε t ht
      (hφ.differentiable (by simp) t) (hBT (hconf ε hε' hI))).symm
  exact ⟨hi, hd.congr_of_eventuallyEq heq⟩

end NumStability.Geometry.Manifold.RiemannianIntegralFirstVariation
