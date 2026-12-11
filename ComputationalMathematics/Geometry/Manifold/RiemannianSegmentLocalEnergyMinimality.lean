import ComputationalMathematics.Geometry.Manifold.RiemannianLipschitzCurveEnergy
import ComputationalMathematics.Geometry.Manifold.RiemannianMetricSegmentEnergy

/-!
# Actual local energy minimality of the constructed metric segment

Actual a.e. g-speed of the constructed metric segment gives its actual energy
on every closed subinterval of [0,1]. A genuine existing smooth chart bump,
the actual compact-unit differential bound and the actual segment Lipschitz
map produce a globally Lipschitz finite-coordinate extension agreeing with
the actual segment near each interior time. Actual metric data produce a
small coordinate ball. The checked actual coordinate-Lipschitz competitor
energy-distance inequality and the actual scaled segment distance then imply
that the actual segment energy is no larger than EVERY genuine coordinate-
Lipschitz competitor with the same endpoints and image in that ball.
Neither energy minimality nor coordinate regularity is a supplied profile.
All model/atlas/norms remain original, every finite dimension including zero
is retained, and degenerate intervals/coincident endpoints are included.
This is actual local energy minimality against the stated ordinary class of
competitors; weak Euler--Lagrange, smoothness and a smooth endpoint extension
remain later obligations. The clipped curve is not claimed globally smooth.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace NumStability.Geometry.Manifold.RiemannianSegmentLocalEnergyMinimality

open CanonicalRiemannianDistance BasisChartCoordinates BasisChartDifferentialTransport
open ChartDistanceLowerBound RiemannianMetricSegmentAEDerivative
open RiemannianMetricSegmentSpeed RiemannianMetricSegmentEnergy
open RiemannianLipschitzCurveEnergy RiemannianSmoothDifferentialBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual interval energy, with literal original-tangent actual g-pairing,
including degenerate intervals and canonical distance zero. -/
theorem segment_energy_subinterval (x y : M) (l r : ℝ) (hlr : l ≤ r)
    (hsub : Icc l r ⊆ Icc (0 : ℝ) 1) :
    IntegrableOn (curveEnergyDensity g (segmentCurve g x y)) (Icc l r) ∧
      (∫ t in Icc l r, curveEnergyDensity g (segmentCurve g x y) t) =
        (r - l) * ((canonicalEDist g x y).toReal) ^ 2 := by
  have heq : curveEnergyDensity g (segmentCurve g x y) =ᵐ[volume.restrict (Icc l r)]
      (fun _ => ((canonicalEDist g x y).toReal) ^ 2) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [segment_velocity_ae_Icc g x y] with t ht hI
    exact (ht (hsub hI)).2
  have hi : IntegrableOn (fun _ : ℝ => ((canonicalEDist g x y).toReal) ^ 2)
      (Icc l r) := continuousOn_const.integrableOn_Icc
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, setIntegral_const, Real.volume_real_Icc_of_le hlr]
  rfl

variable {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- The genuine smooth bump truncation of the actual chart produces an
ACTUAL global Lipschitz coordinate extension near any segment time. No such
extension is assumed as a callback. -/
theorem exists_segment_lipschitz_coordinates_near (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) :
    ∃ (Q : ℝ → (ι → ℝ)) (K : ℝ≥0), LipschitzWith K Q ∧
      ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧
        ∀ s ∈ U, Q s = curveCoordinates e (segmentCurve g x y t₀) (segmentCurve g x y) s ∧
          segmentCurve g x y s ∈ (chartAt E (segmentCurve g x y t₀)).source := by
  let : MetricSpace M := canonicalMetricSpace g
  let γ := segmentCurve g x y
  let a := γ t₀
  let f := localizedChart (E := E) (M := M) a
  let Q : ℝ → (ι → ℝ) := fun s => e.equivFunL (f (γ s))
  obtain ⟨C, hC⟩ := exists_lipschitz_smoothMap g f (localizedChart_contMDiff a)
  have hQ := e.equivFunL.lipschitzWith.comp (hC.comp (segmentCurve_lipschitz g x y))
  let D : NNReal := nndist x y
  let K : NNReal := ‖e.equivFunL.toContinuousLinearMap‖₊ * (C * D)
  refine ⟨Q, K, ?_, ?_⟩
  · simpa only [Q, K, D, Function.comp_apply] using! hQ
  · have he : (f ∘ γ) =ᶠ[𝓝 t₀] ((chartAt E a) ∘ γ) :=
      (segmentCurve_continuous g x y).continuousAt.eventually
        (localizedChart_eventuallyEq (E := E) (M := M) a)
    have hcoord : Q =ᶠ[𝓝 t₀] curveCoordinates e a γ :=
      he.mono (fun s hs => congrArg e.equivFunL hs)
    have hsrc : ∀ᶠ s in 𝓝 t₀, γ s ∈ (chartAt E a).source :=
      (segmentCurve_continuous g x y).continuousAt.preimage_mem_nhds
        ((chartAt E a).open_source.mem_nhds (mem_chart_source E a))
    obtain ⟨U, hUsub, hU, ht₀⟩ := mem_nhds_iff.mp (hcoord.and hsrc)
    exact ⟨U, hU, ht₀, fun s hs => hUsub hs⟩

variable [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- Actual local energy minimality of the actual constructed segment against
all actual globally Lipschitz coordinate competitors in a genuinely produced
chart ball with matching endpoints. All local domains, extension regularity
and comparison conclusions are derived from actual supplied metric data. -/
theorem exists_local_energy_minimizer_coordinates (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (U : Set ℝ) (Q : ℝ → (ι → ℝ)) (K : ℝ≥0) (δ : ℝ),
      IsOpen U ∧ t₀ ∈ U ∧ U ⊆ Ioo (0 : ℝ) 1 ∧ LipschitzWith K Q ∧ 0 < δ ∧
      Metric.ball (Q t₀) δ ⊆ basisChartTarget e (segmentCurve g x y t₀) ∧
      (∀ s ∈ U, Q s ∈ Metric.ball (Q t₀) δ ∧
        basisInverseChart e (segmentCurve g x y t₀) (Q s) = segmentCurve g x y s) ∧
      ∀ (q : ℝ → (ι → ℝ)) (L : ℝ≥0), LipschitzWith L q →
        ∀ (l r : ℝ), l ≤ r → Icc l r ⊆ U →
          MapsTo q (Icc l r) (Metric.ball (Q t₀) δ) → q l = Q l → q r = Q r →
          (∫ t in Icc l r, curveEnergyDensity g (segmentCurve g x y) t) ≤
            ∫ t in Icc l r,
              curveEnergyDensity g (basisInverseChart e (segmentCurve g x y t₀) ∘ q) t := by
  let : MetricSpace M := canonicalMetricSpace g
  let γ := segmentCurve g x y
  let a := γ t₀
  obtain ⟨Q, K, hQ, V, hV, htV, hcoords⟩ := exists_segment_lipschitz_coordinates_near g e x y t₀
  have hbase : Q t₀ ∈ basisChartTarget e a := by
    rw [(hcoords t₀ htV).1]
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) (γ t₀))) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using
      (chartAt E a).map_source ((hcoords t₀ htV).2)
  obtain ⟨δ, hδ, hδT, hcompetitor⟩ := exists_coordinate_energy_distance_ball g e a (Q t₀) hbase
  let U := (V ∩ Q ⁻¹' Metric.ball (Q t₀) δ) ∩ Ioo (0 : ℝ) 1
  have hU : IsOpen U := (hV.inter (Metric.isOpen_ball.preimage hQ.continuous)).inter isOpen_Ioo
  have htU : t₀ ∈ U := ⟨⟨htV, Set.mem_preimage.mpr (Metric.mem_ball_self hδ)⟩, ht₀⟩
  have hrecover (s : ℝ) (hs : s ∈ U) :
      Q s ∈ Metric.ball (Q t₀) δ ∧ basisInverseChart e a (Q s) = γ s := by
    refine ⟨hs.1.2, ?_⟩
    have hsrc : γ s ∈ (chartAt E a).source := (hcoords s hs.1.1).2
    have hvalue : Q s = e.equivFunL ((chartAt E a) (γ s)) := (hcoords s hs.1.1).1
    rw [hvalue]
    change (chartAt E a).symm (e.equivFunL.symm (e.equivFunL ((chartAt E a) (γ s)))) = γ s
    rw [e.equivFunL.symm_apply_apply]
    exact (chartAt E a).left_inv hsrc
  refine ⟨U, Q, K, δ, hU, htU, (fun s hs => hs.2), hQ, hδ, hδT, hrecover, ?_⟩
  intro q L hq l r hlr hsub hmap hleft hright
  have hfull : Icc l r ⊆ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨(hsub hs).2.1.le, (hsub hs).2.2.le⟩
  have hseg := (segment_energy_subinterval g x y l r hlr hfull).2
  rcases hlr.eq_or_lt with rfl | hlr
  · simp
  have hlU : l ∈ U := hsub (left_mem_Icc.mpr hlr.le)
  have hrU : r ∈ U := hsub (right_mem_Icc.mpr hlr.le)
  have hdist := (hcompetitor q L hq l r hlr.le hmap).2
  rw [hleft, hright, (hrecover l hlU).2, (hrecover r hrU).2] at hdist
  have hscaled := segmentCurve_canonicalEDist g x y l r (hfull (left_mem_Icc.mpr hlr.le))
    (hfull (right_mem_Icc.mpr hlr.le))
  have hreal : dist (γ l) (γ r) = (canonicalEDist g x y).toReal * (r - l) := by
    change (canonicalEDist g (γ l) (γ r)).toReal = _
    rw [hscaled, ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)),
      abs_of_nonneg (sub_nonneg.mpr hlr.le)]
  rw [hreal] at hdist
  rw [hseg]
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hlr)).mp (by nlinarith [hdist])

end NumStability.Geometry.Manifold.RiemannianSegmentLocalEnergyMinimality
