import ComputationalMathematics.Geometry.Manifold.RiemannianInverseChartLipschitz
import ComputationalMathematics.Geometry.Manifold.RiemannianMetricCurveSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Actual local Lipschitz coordinate curves: energy controls endpoint distance

An actual globally Lipschitz finite-coordinate curve confined on its genuine
closed time interval to the actual chart target has integrable literal g
energy: actual coordinate derivatives are measurable and bounded, and actual
smooth metric coefficients are continuous on that compact time interval.
Actual inverse-chart local Lipschitz control makes the lifted curve metric
Lipschitz on its interval. The real distance-to-start composition is therefore
absolutely continuous. Genuine Rademacher and actual metric-slope calculus
bound its actual derivative by actual g speed. Scalar FTC and an elementary
integrated-square Cauchy--Schwarz argument give the energy-distance inequality.
The final chart ball and Lipschitz constant are DERIVED from the supplied g,
not supplied as a metric/energy/confinement/geodesic profile. Ordinary global
coordinate-curve Lipschitz regularity and actual image containment are inputs.
Original model/atlas/norms remain unchanged, and all finite dimensions including
zero, degenerate intervals and coincident endpoints are included. No smooth
minimizer or weak Euler--Lagrange conclusion is claimed.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianLipschitzCurveEnergy

open BasisChartCoordinates BasisChartDifferentialTransport ChartDistanceLowerBound
open CanonicalRiemannianDistance RiemannianInverseChartLipschitz RiemannianMetricCurveSlope

/-- The scalar integral Cauchy--Schwarz estimate on an actual finite interval,
proved from the nonnegativity of the actual squared centered function. -/
theorem sq_integral_le_interval_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Icc a b)) (hf2 : IntegrableOn (fun t => f t ^ 2) (Icc a b)) :
    (∫ t in Icc a b, f t) ^ 2 ≤ (b - a) * ∫ t in Icc a b, f t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let I := ∫ t in Icc a b, f t
  let J := ∫ t in Icc a b, f t ^ 2
  let l := b - a
  have hl : 0 < l := sub_pos.mpr hab
  have hnonneg (c : ℝ) : 0 ≤ J - 2 * c * I + c ^ 2 * l := by
    have hconst : IntegrableOn (fun _ : ℝ => c ^ 2) (Icc a b) :=
      continuousOn_const.integrableOn_Icc
    have hfun : (fun t => (f t - c) ^ 2) =
        (fun t => f t ^ 2 - (2 * c) * f t + c ^ 2) := by
      funext t
      ring
    have hn : 0 ≤ ∫ t in Icc a b, (f t - c) ^ 2 := integral_nonneg (fun t => sq_nonneg _)
    have hadd : (∫ t in Icc a b, f t ^ 2 - (2 * c) * f t + c ^ 2) =
        (∫ t in Icc a b, f t ^ 2 - (2 * c) * f t) + ∫ t in Icc a b, c ^ 2 := by
      simpa only [Pi.sub_apply] using integral_add (hf2.sub (hf.const_mul (2 * c))) hconst
    have hsub : (∫ t in Icc a b, f t ^ 2 - (2 * c) * f t) =
        (∫ t in Icc a b, f t ^ 2) - ∫ t in Icc a b, (2 * c) * f t :=
      integral_sub hf2 (hf.const_mul (2 * c))
    rw [hfun, hadd, hsub, integral_const_mul,
      setIntegral_const, Real.volume_real_Icc_of_le hab.le] at hn
    simpa only [I, J, l, smul_eq_mul, mul_comm (b - a)] using hn
  let c := I / l
  have hc : c * l = I := div_mul_cancel₀ I hl.ne'
  have hscaled := mul_nonneg (hnonneg c) hl.le
  change I ^ 2 ≤ l * J
  rw [← hc] at hscaled ⊢
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- Literal energy of the actual curve, using the original tangent carrier. -/
def curveEnergyDensity (γ : ℝ → M) (t : ℝ) : ℝ :=
  g.inner (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))
    (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem inverseChart_coordinate_germ (e : Module.Basis ι ℝ E) (a : M)
    (q : ℝ → (ι → ℝ)) (t : ℝ) (hq : ContinuousAt q t)
    (hz : q t ∈ basisChartTarget e a) :
    basisInverseChart e a (q t) ∈ (chartAt E a).source ∧
      ContinuousAt (basisInverseChart e a ∘ q) t ∧
      curveCoordinates e a (basisInverseChart e a ∘ q) =ᶠ[𝓝 t] q := by
  have hp : basisInverseChart e a (q t) ∈ (chartAt E a).source :=
    (chartAt E a).map_target hz
  have hlin : ContinuousAt (fun z : ι → ℝ => e.equivFunL.symm z) (q t) :=
    e.equivFunL.symm.continuous.continuousAt
  have hlinear : ContinuousAt (fun s : ℝ => e.equivFunL.symm (q s)) t := hlin.comp hq
  have hinv : ContinuousAt ((chartAt E a).symm : E → M) (e.equivFunL.symm (q t)) :=
    (chartAt E a).symm.continuousOn.continuousAt ((chartAt E a).open_target.mem_nhds hz)
  have hc : ContinuousAt (basisInverseChart e a ∘ q) t := by
    have hcomp := ContinuousAt.comp (f := fun s : ℝ => e.equivFunL.symm (q s))
      (g := (chartAt E a).symm) (x := t) hinv hlinear
    simpa only [basisInverseChart, Function.comp_def] using hcomp
  refine ⟨hp, hc, ?_⟩
  filter_upwards [hq.preimage_mem_nhds ((basisChartTarget_isOpen e a).mem_nhds hz)] with s hs
  simp only [curveCoordinates, basisInverseChart, Function.comp_apply,
    (chartAt E a).right_inv hs, e.equivFunL.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- Actual globally Lipschitz coordinate curves have integrable ACTUAL lifted
energy on each actual target-confined compact time interval. Coefficients and
coordinate derivative measurability/bounds are all derived from actual data. -/
theorem coordinate_lipschitz_energy_integrable (e : Module.Basis ι ℝ E) (a : M)
    (q : ℝ → (ι → ℝ)) (L : ℝ≥0) (hq : LipschitzWith L q)
    (l r : ℝ) (hmap : MapsTo q (Icc l r) (basisChartTarget e a)) :
    IntegrableOn (curveEnergyDensity g (basisInverseChart e a ∘ q)) (Icc l r) := by
  let μ := volume.restrict (Icc l r)
  let G := basisCoordinateMetric g e a
  let H : ℝ → ℝ := fun t => deriv q t ⬝ᵥ (G (q t) *ᵥ deriv q t)
  have hGentry (i j : ι) : ContinuousOn (fun t => G (q t) i j) (Icc l r) := by
    have hm := MetricChartDensity.metricChartGram_entry_contMDiffOn g e a i j
    have hi : ContinuousOn (basisInverseChart e a) (basisChartTarget e a) :=
      (chartAt E a).symm.continuousOn.comp e.equivFunL.symm.continuous.continuousOn
        (fun z hz => hz)
    have he : ContinuousOn (fun z => G z i j) (basisChartTarget e a) :=
      hm.continuousOn.comp hi (fun z hz => (chartAt E a).map_target hz)
    exact he.comp hq.continuous.continuousOn hmap
  have hd (i : ι) : AEStronglyMeasurable (fun t => deriv q t i) μ :=
    ((measurable_pi_apply i).comp (measurable_deriv q)).aestronglyMeasurable
  have hdbound (i : ι) (t : ℝ) : ‖deriv q t i‖ ≤ (L : ℝ) :=
    (norm_le_pi_norm (deriv q t) i).trans (norm_deriv_le_of_lipschitz hq)
  have hentry (i j : ι) : Integrable (fun t => G (q t) i j) μ := by
    exact (hGentry i j).integrableOn_Icc
  have hprod (i j : ι) : Integrable (fun t => deriv q t i * G (q t) i j * deriv q t j) μ := by
    have h := ((hentry i j).bdd_mul (hd i)
      (Filter.Eventually.of_forall (hdbound i))).bdd_mul (hd j)
        (Filter.Eventually.of_forall (hdbound j))
    convert h using 1
    funext t
    ring
  have hHint : Integrable H μ := by
    have hs := integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hprod i j))
    simpa only [H, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hs
  have hqAE : ∀ᵐ t ∂μ, DifferentiableAt ℝ q t := ae_restrict_of_ae hq.ae_differentiableAt
  have heq : curveEnergyDensity g (basisInverseChart e a ∘ q) =ᵐ[μ] H := by
    filter_upwards [hqAE, ae_restrict_mem measurableSet_Icc] with t ht hI
    obtain ⟨hp, hc, hcoord⟩ := inverseChart_coordinate_germ e a q t hq.continuous.continuousAt (hmap hI)
    have hderiv := ht.hasDerivAt.congr_of_eventuallyEq hcoord
    have hmetric := metric_pairing_of_coordinate_hasDerivAt g e a
      (basisInverseChart e a ∘ q) t hc hp (deriv q t) hderiv
    have hcoordval : curveCoordinates e a (basisInverseChart e a ∘ q) t = q t := hcoord.eq_of_nhds
    simpa only [curveEnergyDensity, hcoordval] using hmetric
  exact hHint.congr heq.symm

private theorem curveEnergyDensity_nonneg (γ : ℝ → M) (t : ℝ) :
    0 ≤ curveEnergyDensity g γ t := by
  let v := mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)
  change 0 ≤ g.inner (γ t) v v
  by_cases hv : v = 0
  · simpa only [hv, map_zero] using (le_rfl : (0 : ℝ) ≤ 0)
  · exact (g.pos (γ t) v hv).le

variable [T3Space M] [PreconnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
private theorem energy_distance_of_inverseChart_lipschitz
    (e : Module.Basis ι ℝ E) (a : M) (B : Set (ι → ℝ))
    (hBT : B ⊆ basisChartTarget e a) (K : ℝ≥0)
    (hK : letI : MetricSpace M := canonicalMetricSpace g;
      LipschitzOnWith K (basisInverseChart e a) B)
    (q : ℝ → (ι → ℝ)) (L : ℝ≥0) (hq : LipschitzWith L q)
    (l r : ℝ) (hlr : l ≤ r) (hmap : MapsTo q (Icc l r) B) :
    letI : MetricSpace M := canonicalMetricSpace g
    dist (basisInverseChart e a (q l)) (basisInverseChart e a (q r)) ^ 2 ≤
      (r - l) * ∫ t in Icc l r, curveEnergyDensity g (basisInverseChart e a ∘ q) t := by
  let : MetricSpace M := canonicalMetricSpace g
  let γ := basisInverseChart e a ∘ q
  let energy := curveEnergyDensity g γ
  let ρ : ℝ → ℝ := fun t => dist (γ l) (γ t)
  have hγLip : LipschitzOnWith (K * L) γ (Icc l r) :=
    hK.comp hq.lipschitzOnWith hmap
  have hρLip : LipschitzOnWith (K * L) ρ (Icc l r) := by
    simpa only [one_mul] using! (LipschitzWith.dist_right (γ l)).comp_lipschitzOnWith hγLip
  have hρLipU : LipschitzOnWith (K * L) ρ (uIcc l r) := by
    simpa only [uIcc_of_le hlr] using hρLip
  have hρAC : AbsolutelyContinuousOnInterval ρ l r :=
    hρLipU.absolutelyContinuousOnInterval
  have hEint : IntegrableOn energy (Icc l r) :=
    coordinate_lipschitz_energy_integrable g e a q L hq l r (hmap.mono_right hBT)
  have hboundIoo : ∀ᵐ t ∂volume, t ∈ Ioo l r → (deriv ρ t) ^ 2 ≤ energy t := by
    filter_upwards [hq.ae_differentiableAt, hρAC.ae_differentiableAt] with t htq htρ ht
    have htIcc : t ∈ Icc l r := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hp, hc, hcoord⟩ := inverseChart_coordinate_germ e a q t hq.continuous.continuousAt
      (hBT (hmap htIcc))
    have hqCoord := htq.hasDerivAt.congr_of_eventuallyEq hcoord
    have hρDiff : DifferentiableAt ℝ ρ t := htρ (by simpa only [uIcc_of_le hlr] using htIcc)
    have h := lipschitz_real_deriv_le_metricSpeed g e a γ t hc hp (deriv q t) hqCoord
      (dist (γ l)) (LipschitzWith.dist_right (γ l)) (deriv ρ t) hρDiff.hasDerivAt
    have hEnn := curveEnergyDensity_nonneg g γ t
    change |deriv ρ t| ≤ Real.sqrt (energy t) at h
    have hs := (sq_le_sq₀ (abs_nonneg (deriv ρ t)) (Real.sqrt_nonneg (energy t))).mpr h
    rw [sq_abs, Real.sq_sqrt hEnn] at hs
    exact hs
  have hbound : ∀ᵐ t ∂volume.restrict (Icc l r), (deriv ρ t) ^ 2 ≤ energy t := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hboundIoo,
      (Ioo_ae_eq_Icc' (measure_singleton l) (measure_singleton r) :
        Ioo l r =ᵐ[volume] Icc l r)] with t ht hI hcc
    exact ht (hI.mpr hcc)
  have hsqmeas : AEStronglyMeasurable (fun t => (deriv ρ t) ^ 2)
      (volume.restrict (Icc l r)) := by
    have h := aestronglyMeasurable_deriv ρ (volume.restrict (Icc l r))
    simpa only [pow_two] using! h.mul h
  have hsqint : IntegrableOn (fun t => (deriv ρ t) ^ 2) (Icc l r) :=
    hEint.mono' hsqmeas
      (hbound.mono fun t ht => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (deriv ρ t))] using ht)
  have hdint : IntegrableOn (deriv ρ) (Icc l r) := by
    have h := hρAC.intervalIntegrable_deriv
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlr] at h
    exact h
  have hFTC : (∫ t in Icc l r, deriv ρ t) = dist (γ l) (γ r) := by
    have h := hρAC.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc] at h
    simpa only [ρ, dist_self, sub_zero] using h
  have hCS := sq_integral_le_interval_integral_sq hlr hdint hsqint
  rw [hFTC] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left
    (integral_mono_ae hsqint hEint hbound) (sub_nonneg.mpr hlr))

set_option backward.isDefEq.respectTransparency false in
/-- The actual supplied metric produces a genuine small coordinate ball on
which every actual globally Lipschitz coordinate curve confined on [l,r] has
integrable actual metric energy and the actual endpoint energy-distance bound.
All radius, inverse-Lipschitz and analytic hypotheses are discharged. -/
theorem exists_coordinate_energy_distance_ball (e : Module.Basis ι ℝ E) (a : M)
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a) :
    ∃ δ > (0 : ℝ), Metric.ball x δ ⊆ basisChartTarget e a ∧
      ∀ (q : ℝ → (ι → ℝ)) (L : ℝ≥0), LipschitzWith L q →
        ∀ (l r : ℝ), l ≤ r → MapsTo q (Icc l r) (Metric.ball x δ) →
          IntegrableOn (curveEnergyDensity g (basisInverseChart e a ∘ q)) (Icc l r) ∧
          letI : MetricSpace M := canonicalMetricSpace g
          dist (basisInverseChart e a (q l)) (basisInverseChart e a (q r)) ^ 2 ≤
            (r - l) * ∫ t in Icc l r, curveEnergyDensity g (basisInverseChart e a ∘ q) t := by
  let : MetricSpace M := canonicalMetricSpace g
  obtain ⟨δ, hδ, hδT, K, hK⟩ := exists_lipschitzOn_basisInverseChart g e a x hx
  refine ⟨δ, hδ, hδT, fun q L hq l r hlr hmap => ?_⟩
  exact ⟨coordinate_lipschitz_energy_integrable g e a q L hq l r (hmap.mono_right hδT),
    energy_distance_of_inverseChart_lipschitz g e a (Metric.ball x δ) hδT K hK q L hq l r hlr hmap⟩

end NumStability.Geometry.Manifold.RiemannianLipschitzCurveEnergy
