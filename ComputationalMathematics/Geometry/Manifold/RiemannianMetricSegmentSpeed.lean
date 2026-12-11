import ComputationalMathematics.Geometry.Manifold.ChartDistanceLowerBound
import ComputationalMathematics.Geometry.Manifold.RiemannianMetricSegmentAEDerivative
import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicVelocity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed

/-!
# Actual interior metric speed of the constructed Riemannian metric segment

The actual derivative is a limit of actual vector slopes.
Continuity of the literal frozen Gram expression and its proved homogeneity
identify the frozen chord quotient limit without any new norm or triangle
inequality. The already proved actual upper/lower chart distance estimates
and actual dyadic-segment distance identity squeeze this limit to the actual
endpoint distance. All comparison hypotheses come from the actual supplied
metric and the actual constructed segment, not a speed/geodesic profile.
An actual inverse-chart derivative germ then identifies true manifold velocity.
Actual Rademacher gives the resulting speed and energy identities almost
everywhere locally in the OPEN interval. Endpoint corners of the clipped
curve are excluded explicitly. This does not assert that the clipped curve
is smooth, nor establish the remaining smooth minimizing-geodesic extension.
Original model/atlas/norms remain unchanged; g-fiber norms occur only as actual
path velocity norms. Empty finite bases/coincident endpoints are included.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal Matrix BigOperators Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.RiemannianMetricSegmentSpeed

open NumStability.Analysis.Geometry.CompactMetricEllipsoids
open FrozenMetricGramComparison BasisChartCoordinates ChartDistancePathControl ChartDistanceLowerBound
open CanonicalRiemannianDistance CanonicalRiemannianMetricSegment
open RiemannianMetricSegmentAEDerivative RiemannianGeodesicSmoothCurve
open RiemannianGeodesicVelocity RiemannianGeodesicEnergy

variable {ι : Type*} [Fintype ι]

/-- An actual vector derivative has the literal fixed-Gram slope-norm limit.
No Gram norm is installed as a typeclass instance. -/
theorem frozenGram_tendsto_slope (A : Matrix ι ι ℝ)
    {q : ℝ → (ι → ℝ)} {v : ι → ℝ} {t : ℝ} (hq : HasDerivAt q v t) :
    Tendsto (fun s => Real.sqrt (slope q t s ⬝ᵥ (A *ᵥ slope q t s)))
      (𝓝[≠] t) (𝓝 (Real.sqrt (v ⬝ᵥ (A *ᵥ v)))) := by
  have hquad : Continuous (fun w : ι → ℝ => w ⬝ᵥ (A *ᵥ w)) := by
    have hsum : Continuous (fun w : ι → ℝ => ∑ i, ∑ j, w i * A i j * w j) :=
      continuous_finsetSum Finset.univ (fun i _ =>
        continuous_finsetSum Finset.univ (fun j _ =>
          ((continuous_apply i).mul continuous_const).mul (continuous_apply j)))
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hsum
  exact (hquad.sqrt.continuousAt.tendsto).comp hq.tendsto_slope

/-- True homogeneity of the actual quadratic expression gives its chord
quotient identity, including the zero-denominator algebraic convention. -/
theorem frozenGram_slope_eq_div (A : Matrix ι ι ℝ)
    (q : ℝ → (ι → ℝ)) (t s : ℝ) :
    Real.sqrt (slope q t s ⬝ᵥ (A *ᵥ slope q t s)) =
      Real.sqrt ((q s - q t) ⬝ᵥ (A *ᵥ (q s - q t))) / |s - t| := by
  have h := gramNorm_smul (fun _ : Unit => A) () ((s - t)⁻¹) (q s - q t)
  simpa only [gramNorm, quadratic, slope_def_module, abs_inv, div_eq_mul_inv,
    mul_comm] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The actual clipped curve has the actual scaled distance identity inside
its genuine parameter interval; no assertion is made outside that interval. -/
theorem segmentCurve_canonicalEDist (x y : M) (t s : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    canonicalEDist g (segmentCurve g x y t) (segmentCurve g x y s) =
      ENNReal.ofReal ((canonicalEDist g x y).toReal * |s - t|) := by
  let : MetricSpace M := canonicalMetricSpace g
  have h := dyadicExtension_dist g x y (⟨t, ht⟩ : Icc (0 : ℝ) 1) ⟨s, hs⟩
  have hd : dist (segmentCurve g x y t) (segmentCurve g x y s) =
      dist x y * |s - t| := by
    simpa only [segmentCurve, projIcc_of_mem zero_le_one ht, projIcc_of_mem zero_le_one hs,
      Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using h
  rw [← canonicalMetricSpace_edist, edist_dist, hd, canonicalMetricSpace_dist]

variable [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- At every actual interior coordinate differentiability point of the actual
segment, the genuine frozen-Gram speed equals the actual endpoint distance.
The full two-sided comparison is discharged by actual metric chart theorems. -/
theorem segment_coordinate_speed (e : Module.Basis ι ℝ E) (a x y : M)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : segmentCurve g x y t ∈ (chartAt E a).source) (v : ι → ℝ)
    (hq : HasDerivAt (curveCoordinates e a (segmentCurve g x y)) v t) :
    gramNorm (basisCoordinateMetric g e a)
      (curveCoordinates e a (segmentCurve g x y) t) v = (canonicalEDist g x y).toReal := by
  let : MetricSpace M := canonicalMetricSpace g
  let γ := segmentCurve g x y
  let q := curveCoordinates e a γ
  let z := q t
  let A := basisCoordinateMetric g e a z
  let D := (canonicalEDist g x y).toReal
  let N := Real.sqrt (v ⬝ᵥ (A *ᵥ v))
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hz : z ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) (γ t))) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hγ : Continuous γ := segmentCurve_continuous g x y
  have hinverse (s : ℝ) (hs : γ s ∈ (chartAt E a).source) :
      (chartAt E a).symm (e.equivFunL.symm (q s)) = γ s := by
    simp only [q, curveCoordinates, e.equivFunL.symm_apply_apply, (chartAt E a).left_inv hs]
  have hslim : Tendsto (fun s => Real.sqrt (slope q t s ⬝ᵥ (A *ᵥ slope q t s)))
      (𝓝[≠] t) (𝓝 N) := frozenGram_tendsto_slope A hq
  have hεbounds (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
      (1 - ε) * N ≤ D ∧ D ≤ (1 + ε) * N := by
    obtain ⟨rU, hrU, _, hupper⟩ := exists_chart_distance_upper g e a z hz ε hε
    obtain ⟨rL, hrL, hlower⟩ := exists_chart_distance_lower g e a (γ t) hp ε hε hε1
    have hnearU : ∀ᶠ s in 𝓝 t, q s ∈ Metric.ball z rU :=
      hq.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hrU)
    have hnearL : ∀ᶠ s in 𝓝 t, dist (γ t) (γ s) < rL := by
      have hlim : Tendsto (fun s => dist (γ t) (γ s)) (𝓝 t) (𝓝 (0 : ℝ)) := by
        have hconst : Tendsto (fun _ : ℝ => γ t) (𝓝 t) (𝓝 (γ t)) := tendsto_const_nhds
        have hcurve : Tendsto γ (𝓝 t) (𝓝 (γ t)) := hγ.continuousAt
        simpa only [dist_self] using hconst.dist hcurve
      exact hlim.eventually (gt_mem_nhds hrL)
    have hnearSource : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E a).source :=
      hγ.continuousAt.preimage_mem_nhds ((chartAt E a).open_source.mem_nhds hp)
    have hnearIoo : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds ht.1 ht.2
    have hne : ∀ᶠ s in 𝓝[≠] t, s ≠ t :=
      (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)
    have hevent : ∀ᶠ s in 𝓝[≠] t,
        (1 - ε) * Real.sqrt (slope q t s ⬝ᵥ (A *ᵥ slope q t s)) ≤ D ∧
        D ≤ (1 + ε) * Real.sqrt (slope q t s ⬝ᵥ (A *ᵥ slope q t s)) := by
      filter_upwards [hnearU.filter_mono nhdsWithin_le_nhds,
        hnearL.filter_mono nhdsWithin_le_nhds,
        hnearSource.filter_mono nhdsWithin_le_nhds,
        hnearIoo.filter_mono nhdsWithin_le_nhds, hne] with s hsU hsL hsSource hsI hsne
      have hδ : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hsne)
      have hmetric : canonicalEDist g (γ t) (γ s) < ENNReal.ofReal rL := by
        rw [← canonicalMetricSpace_edist, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hrL).mpr hsL
      have hlo := (hlower (γ s) hmetric).2
      have hup := hupper (q s) hsU
      change canonicalEDist g ((chartAt E a).symm (e.equivFunL.symm (q t)))
        ((chartAt E a).symm (e.equivFunL.symm (q s))) ≤ _ at hup
      rw [hinverse t hp, hinverse s hsSource] at hup
      have heq := segmentCurve_canonicalEDist g x y t s ⟨ht.1.le, ht.2.le⟩
        ⟨hsI.1.le, hsI.2.le⟩
      change canonicalEDist g (γ t) (γ s) = ENNReal.ofReal (D * |s - t|) at heq
      rw [heq] at hlo hup
      have hloreal : (1 - ε) * Real.sqrt ((q s - q t) ⬝ᵥ (A *ᵥ (q s - q t))) ≤
          D * |s - t| :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD (abs_nonneg _))).mp hlo
      have hupreal : D * |s - t| ≤
          (1 + ε) * Real.sqrt ((q s - q t) ⬝ᵥ (A *ᵥ (q s - q t))) :=
        (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp hup
      simp only [frozenGram_slope_eq_div]
      constructor
      · rw [← mul_div_assoc]
        exact (div_le_iff₀ hδ).mpr hloreal
      · rw [← mul_div_assoc]
        exact (le_div_iff₀ hδ).mpr hupreal
    exact ⟨le_of_tendsto ((tendsto_const_nhds.sub tendsto_const_nhds).mul hslim)
        (hevent.mono fun s hs => hs.1),
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_const_nhds.mul hslim) (hevent.mono fun s hs => hs.2)⟩
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε :=
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  have hεlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hεevent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 := hεpos.and hεlt
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds
  have hminus : Tendsto (fun ε : ℝ => (1 - ε) * N) (𝓝[>] (0 : ℝ)) (𝓝 N) := by
    simpa only [sub_zero, one_mul] using (hone.sub hid).mul_const N
  have hplus : Tendsto (fun ε : ℝ => (1 + ε) * N) (𝓝[>] (0 : ℝ)) (𝓝 N) := by
    simpa only [add_zero, one_mul] using (hone.add hid).mul_const N
  exact le_antisymm
    (le_of_tendsto hminus (hεevent.mono fun ε h => (hεbounds ε h.1 h.2).1))
    (le_of_tendsto_of_tendsto tendsto_const_nhds hplus
      (hεevent.mono fun ε h => (hεbounds ε h.1 h.2).2))

set_option backward.isDefEq.respectTransparency false in
omit [T3Space M] [PreconnectedSpace M] [CompactSpace M] [DecidableEq ι] in
private theorem metric_pairing_of_coordinate_hasDerivAt (e : Module.Basis ι ℝ E)
    (a : M) (γ : ℝ → M) (t : ℝ) (hγ : ContinuousAt γ t)
    (hp : γ t ∈ (chartAt E a).source) (v : ι → ℝ)
    (hq : HasDerivAt (curveCoordinates e a γ) v t) :
    g.inner (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)) =
      v ⬝ᵥ (basisCoordinateMetric g e a (curveCoordinates e a γ t) *ᵥ v) := by
  let q := curveCoordinates e a γ
  let α : ℝ → (ι → ℝ) × (ι → ℝ) := fun s => (q s, v)
  have hz : (α t).1 ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) (γ t))) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have he : liftedCurve e a α =ᶠ[𝓝 t] γ := by
    filter_upwards [hγ.preimage_mem_nhds ((chartAt E a).open_source.mem_nhds hp)] with s hs
    simp only [liftedCurve, α, q, curveCoordinates, e.equivFunL.symm_apply_apply,
      (chartAt E a).left_inv hs]
  have hmf : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t =
      mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t := he.mfderiv_eq
  have hv := mfderiv_liftedCurve_of_position_hasDerivAt e a α t hz hq
  have hmetric := metricEnergy_eq_actualMetric g e a α t hz
  calc
    _ = g.inner (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t 1)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t 1) := by
      rw [hmf]
      rfl
    _ = g.inner (γ t) (liftedVelocity e a α t) (liftedVelocity e a α t) := by rw [hv]
    _ = metricEnergy (basisCoordinateMetric g e a) α t := by
      rw [← he.eq_of_nhds]
      exact hmetric.symm
    _ = _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual manifold velocity norm at an interior coordinate derivative
point equals the actual endpoint distance; no global smoothness is inferred. -/
theorem segment_velocity_norm (e : Module.Basis ι ℝ E) (a x y : M)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : segmentCurve g x y t ∈ (chartAt E a).source) (v : ι → ℝ)
    (hq : HasDerivAt (curveCoordinates e a (segmentCurve g x y)) v t) :
    letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
      ⟨g.toRiemannianMetric⟩
    ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ)‖ =
      (canonicalEDist g x y).toReal := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  rw [norm_eq_sqrt_real_inner]
  have hm := metric_pairing_of_coordinate_hasDerivAt g e a (segmentCurve g x y) t
    (segmentCurve_continuous g x y).continuousAt hp v hq
  change Real.sqrt (g.inner (segmentCurve g x y t) _ _) = _
  rw [hm]
  exact segment_coordinate_speed g e a x y t ht hp v hq

set_option backward.isDefEq.respectTransparency false in
/-- Genuine actual Rademacher and the two-sided distance argument give local
a.e. interior actual g-speed D and actual unaveraged squared speed D squared.
Endpoints are explicitly omitted; no smoothness outside the interval is stated. -/
theorem segment_velocity_ae_near (e : Module.Basis ι ℝ E) (x y : M) (t₀ : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧
      letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
        ⟨g.toRiemannianMetric⟩
      ∀ᵐ t ∂volume, t ∈ U ∩ Ioo (0 : ℝ) 1 →
        ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ)‖ =
            (canonicalEDist g x y).toReal ∧
        g.inner (segmentCurve g x y t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ)) =
            ((canonicalEDist g x y).toReal) ^ 2 := by
  let : FiniteDimensional ℝ E := e.finiteDimensional_of_finite
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  let γ := segmentCurve g x y
  let a := γ t₀
  obtain ⟨V, hV, ht₀, hAE⟩ := segment_coordinates_ae_differentiable_near g x y t₀
  let U := V ∩ γ ⁻¹' (chartAt E a).source
  have hU : IsOpen U := hV.inter ((chartAt E a).open_source.preimage
    (segmentCurve_continuous g x y))
  refine ⟨U, hU, ⟨ht₀, mem_chart_source E a⟩, ?_⟩
  filter_upwards [hAE] with t ht htu
  have hp : γ t ∈ (chartAt E a).source := htu.1.2
  have hraw := ht htu.1.1
  have hcoord : DifferentiableAt ℝ (curveCoordinates e a γ) t :=
    e.equivFunL.toContinuousLinearMap.differentiableAt.comp t hraw
  have hn := segment_velocity_norm g e a x y t htu.2 hp (deriv (curveCoordinates e a γ) t)
    hcoord.hasDerivAt
  refine ⟨hn, ?_⟩
  change inner ℝ (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))
    (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)) = _
  rw [real_inner_self_eq_norm_sq, hn]

end NumStability.Geometry.Manifold.RiemannianMetricSegmentSpeed
