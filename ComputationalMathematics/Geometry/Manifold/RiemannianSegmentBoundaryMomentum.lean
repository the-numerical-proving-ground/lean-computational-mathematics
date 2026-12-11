import ComputationalMathematics.Geometry.Manifold.RiemannianSegmentCoordinateMomentum

/-!
# Actual AC coordinate momentum on closed endpoint intervals

This boundary producer removes the interior base-time
restriction while preserving actual open-time coordinate recovery. Its
competitor intervals are explicitly contained in [0,1], where the actual
segment energy and scaled-distance identities hold. Thus it works at base
times 0 and 1 without asserting smoothness of the clipped outside curve.
Actual energy minimality, dominated first variation and scalar-basis tests
again derive ALL weak derivative identities and actual AC momentum on every
closed comparison interval, including one-sided endpoint intervals. Endpoint
momentum is a constructed AC value; no initial velocity limit is supplied.
All original model/Pi/tangent norms, zero dimensions and degenerate intervals
are retained. One-sided ODE and genuine smooth endpoint extensions are later
conclusions, not profiles assumed here. Existing accepted parents unchanged.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianSegmentBoundaryMomentum

open CanonicalRiemannianDistance BasisChartCoordinates BasisChartDifferentialTransport
open ChartDistanceLowerBound RiemannianMetricSegmentAEDerivative
open RiemannianMetricSegmentSpeed RiemannianMetricSegmentEnergy
open RiemannianLipschitzCurveEnergy RiemannianSegmentLocalEnergyMinimality
open RiemannianCoordinateVariations RiemannianIntegralFirstVariation
open RiemannianSegmentCoordinateMomentum
open NumStability.Analysis.Calculus.WeakDerivativeRepresentative
open NumStability.Analysis.Calculus.WeakDerivativePrimitives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_boundary_energy_minimizer_coordinates (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) :
    ∃ (U : Set ℝ) (Q : ℝ → (ι → ℝ)) (K : ℝ≥0) (δ : ℝ),
      IsOpen U ∧ t₀ ∈ U ∧ LipschitzWith K Q ∧ 0 < δ ∧
      Metric.ball (Q t₀) δ ⊆ basisChartTarget e (segmentCurve g x y t₀) ∧
      (∀ s ∈ U, Q s ∈ Metric.ball (Q t₀) δ ∧
        basisInverseChart e (segmentCurve g x y t₀) (Q s) = segmentCurve g x y s) ∧
      ∀ (q : ℝ → (ι → ℝ)) (L : ℝ≥0), LipschitzWith L q →
        ∀ (l r : ℝ), l ≤ r → Icc l r ⊆ U → Icc l r ⊆ Icc (0 : ℝ) 1 →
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
  let U := V ∩ Q ⁻¹' Metric.ball (Q t₀) δ
  have hU : IsOpen U := hV.inter (Metric.isOpen_ball.preimage hQ.continuous)
  have htU : t₀ ∈ U := ⟨htV, Set.mem_preimage.mpr (Metric.mem_ball_self hδ)⟩
  have hrecover (s : ℝ) (hs : s ∈ U) :
      Q s ∈ Metric.ball (Q t₀) δ ∧ basisInverseChart e a (Q s) = γ s := by
    refine ⟨hs.2, ?_⟩
    have hsrc : γ s ∈ (chartAt E a).source := (hcoords s hs.1).2
    have hvalue : Q s = e.equivFunL ((chartAt E a) (γ s)) := (hcoords s hs.1).1
    rw [hvalue]
    change (chartAt E a).symm (e.equivFunL.symm (e.equivFunL ((chartAt E a) (γ s)))) = γ s
    rw [e.equivFunL.symm_apply_apply]
    exact (chartAt E a).left_inv hsrc
  refine ⟨U, Q, K, δ, hU, htU, hQ, hδ, hδT, hrecover, ?_⟩
  intro q L hq l r hlr hsub hfull hmap hleft hright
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

set_option backward.isDefEq.respectTransparency false in
private theorem exists_boundary_weakEulerLagrange_coordinates (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) :
    ∃ (U : Set ℝ) (Q : ℝ → (ι → ℝ)) (K : ℝ≥0) (δ : ℝ),
      IsOpen U ∧ t₀ ∈ U ∧ LipschitzWith K Q ∧ 0 < δ ∧
      Metric.ball (Q t₀) δ ⊆ basisChartTarget e (segmentCurve g x y t₀) ∧
      (∀ s ∈ U, Q s ∈ Metric.ball (Q t₀) δ ∧
        basisInverseChart e (segmentCurve g x y t₀) (Q s) = segmentCurve g x y s) ∧
      ∀ (l r : ℝ), l ≤ r → Icc l r ⊆ U → Icc l r ⊆ Icc (0 : ℝ) 1 →
        ∀ φ : ℝ → (ι → ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo l r →
          IntegrableOn (firstVariationDensity g e (segmentCurve g x y t₀) Q φ) (Icc l r) ∧
          IsLocalMin (fun ε => ∫ t in Icc l r,
            curveEnergyDensity g
              (basisInverseChart e (segmentCurve g x y t₀) ∘ variation Q φ ε) t) 0 ∧
          HasDerivAt (fun ε => ∫ t in Icc l r,
            curveEnergyDensity g
              (basisInverseChart e (segmentCurve g x y t₀) ∘ variation Q φ ε) t) 0 0 ∧
          (∫ t in Icc l r,
            firstVariationDensity g e (segmentCurve g x y t₀) Q φ t) = 0 := by
  obtain ⟨U, Q, K, δ, hU, htU, hQ, hδ, hBT, hrecover, hcompetitor⟩ :=
    exists_boundary_energy_minimizer_coordinates g e x y t₀
  refine ⟨U, Q, K, δ, hU, htU, hQ, hδ, hBT, hrecover, ?_⟩
  intro l r hlr hsub hfull φ hφ hsupp
  let γ := segmentCurve g x y
  let a := γ t₀
  let F : ℝ → ℝ := fun ε => ∫ t in Icc l r,
    curveEnergyDensity g (basisInverseChart e a ∘ variation Q φ ε) t
  have hmap : MapsTo Q (Icc l r) (Metric.ball (Q t₀) δ) :=
    fun t ht => (hrecover t (hsub ht)).1
  have hφc : HasCompactSupport φ := by
    change IsCompact (tsupport φ)
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ)
      (fun t ht => ⟨(hsupp ht).1.le, (hsupp ht).2.le⟩)
  have hFzero : F 0 = ∫ t in Icc l r, curveEnergyDensity g γ t := by
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact Filter.Eventually.of_forall fun t ht => by
      have he : (basisInverseChart e a ∘ variation Q φ 0) =ᶠ[𝓝 t] γ := by
        filter_upwards [hU.mem_nhds (hsub ht)] with s hs
        simpa only [Function.comp_apply, variation, zero_smul, add_zero] using
          (hrecover s hs).2
      have hm : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E))
          (basisInverseChart e a ∘ variation Q φ 0) t =
          mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t := he.mfderiv_eq
      unfold curveEnergyDensity
      rw [hm, he.eq_of_nhds]
  obtain ⟨η, hη, hconf⟩ :=
    exists_variation_ball_radius Q φ hQ.continuous hφ.continuous (Q t₀) δ l r hmap
  have hmin : IsLocalMin F 0 := by
    change ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), F 0 ≤ F ε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with ε hε
    have heps : |ε| < η := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hε
    obtain ⟨L, hL⟩ := variation_lipschitz Q φ K hQ hφ hφc ε
    obtain ⟨hleft, hright⟩ := variation_endpoints Q φ l r ε hsupp
    rw [hFzero]
    exact hcompetitor (variation Q φ ε) L hL l r hlr hsub hfull
      (hconf ε heps) hleft hright
  obtain ⟨hi, hd⟩ := variation_actualEnergy_hasDerivAt g e a Q φ K hQ hφ
    (Q t₀) δ l r hBT hmap
  have hzero : (∫ t in Icc l r, firstVariationDensity g e a Q φ t) = 0 :=
    hmin.hasDerivAt_eq_zero hd
  refine ⟨hi, hmin, ?_, hzero⟩
  simpa only [hzero] using hd

set_option backward.isDefEq.respectTransparency false in
/-- Actual AC momentum near ANY base time, particularly 0 and 1, on actual
closed competitor intervals within [0,1]. All identities are derived. -/
theorem exists_boundary_absolutelyContinuous_momentum (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) :
    ∃ (U : Set ℝ) (Q : ℝ → (ι → ℝ)) (K : ℝ≥0) (δ : ℝ),
      IsOpen U ∧ t₀ ∈ U ∧ LipschitzWith K Q ∧ 0 < δ ∧
      Metric.ball (Q t₀) δ ⊆ basisChartTarget e (segmentCurve g x y t₀) ∧
      (∀ s ∈ U, Q s ∈ Metric.ball (Q t₀) δ ∧
        basisInverseChart e (segmentCurve g x y t₀) (Q s) = segmentCurve g x y s) ∧
      ∀ l r : ℝ, l ≤ r → Icc l r ⊆ U → Icc l r ⊆ Icc (0 : ℝ) 1 → ∀ i : ι,
        IntegrableOn (fun t => coordinateMomentum g e (segmentCurve g x y t₀) Q t i) (Icc l r) ∧
        IntervalIntegrable (fun t => coordinateForce g e (segmentCurve g x y t₀) Q t i)
          volume l r ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo l r →
          (∫ t, deriv η t * coordinateMomentum g e (segmentCurve g x y t₀) Q t i) =
            -(∫ t, η t * coordinateForce g e (segmentCurve g x y t₀) Q t i)) ∧
        ∃ c : ℝ,
          (∀ᵐ t, t ∈ Ioo l r → coordinateMomentum g e (segmentCurve g x y t₀) Q t i =
            c + ∫ s in l..t, coordinateForce g e (segmentCurve g x y t₀) Q s i) ∧
          AbsolutelyContinuousOnInterval
            (fun t => c + ∫ s in l..t, coordinateForce g e (segmentCurve g x y t₀) Q s i) l r ∧
          (∀ᵐ t, t ∈ uIcc l r → HasDerivAt
            (fun t => c + ∫ s in l..t, coordinateForce g e (segmentCurve g x y t₀) Q s i)
              (coordinateForce g e (segmentCurve g x y t₀) Q t i) t) := by
  obtain ⟨U, Q, K, δ, hU, htU, hQ, hδ, hBT, hrecover, hEL⟩ :=
    exists_boundary_weakEulerLagrange_coordinates g e x y t₀
  refine ⟨U, Q, K, δ, hU, htU, hQ, hδ, hBT, hrecover, ?_⟩
  intro l r hlr hsub hfull i
  let a := segmentCurve g x y t₀
  let P : ℝ → ℝ := fun t => coordinateMomentum g e a Q t i
  let F : ℝ → ℝ := fun t => coordinateForce g e a Q t i
  have hmap : MapsTo Q (Icc l r) (basisChartTarget e a) :=
    fun t ht => hBT (hrecover t (hsub ht)).1
  obtain ⟨hP, hFi⟩ := coordinateMomentum_force_integrable g e a Q K hQ l r hmap i
  have hF : IntervalIntegrable F volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr hFi
  have hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo l r → (∫ t, deriv η t * P t) = -(∫ t, η t * F t) := by
    intro η hη hηc hηsupp
    let φ : ℝ → (ι → ℝ) := fun t => η t • (Pi.single i (1 : ℝ) : ι → ℝ)
    have hφ : ContDiff ℝ ∞ φ := hη.smul contDiff_const
    have hφsupp : tsupport φ ⊆ Ioo l r :=
      (tsupport_smul_subset_left η (fun _ => (Pi.single i (1 : ℝ) : ι → ℝ))).trans hηsupp
    have hz := (hEL l r hlr hsub hfull φ hφ hφsupp).2.2.2
    have hηdC : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη).2.continuous
    have hηdP : IntegrableOn (fun t => deriv η t * P t) (Icc l r) := by
      have hi := hP.mul_of_top_right
        (hηdC.memLp_top_of_hasCompactSupport hηc.deriv (volume.restrict (Icc l r)))
      simpa only [Pi.mul_apply] using! hi
    have hηF : IntegrableOn (fun t => η t * F t) (Icc l r) := by
      have hi := hFi.mul_of_top_right
        (hη.continuous.memLp_top_of_hasCompactSupport hηc (volume.restrict (Icc l r)))
      simpa only [Pi.mul_apply] using! hi
    have he : (∫ t in Icc l r, firstVariationDensity g e a Q φ t) =
        ∫ t in Icc l r, deriv η t * P t + η t * F t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        firstVariationDensity_scalar_test g e a Q η hη i t
    rw [he, integral_add hηdP hηF] at hz
    have hleft : (∫ t in Icc l r, deriv η t * P t) = ∫ t, deriv η t * P t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        have hnt : t ∉ tsupport (deriv η) := fun h =>
          ht ⟨(hηsupp (tsupport_deriv_subset h)).1.le,
            (hηsupp (tsupport_deriv_subset h)).2.le⟩
        simp only [image_eq_zero_of_notMem_tsupport hnt, zero_mul])
    have hright : (∫ t in Icc l r, η t * F t) = ∫ t, η t * F t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        have hnt : t ∉ tsupport η := fun h => ht ⟨(hηsupp h).1.le, (hηsupp h).2.le⟩
        simp only [image_eq_zero_of_notMem_tsupport hnt, zero_mul])
    rw [hleft, hright] at hz
    linarith
  refine ⟨hP, hF, hw, ?_⟩
  rcases hlr.eq_or_lt with hsame | hlt
  · subst r
    obtain ⟨hAC, hAE⟩ := intervalPrimitive_absolutelyContinuous_ae_hasDerivAt F l l hF
    refine ⟨0, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun t ht => (not_lt_of_ge ht.1.le ht.2).elim
    · simpa only [zero_add] using hAC
    · simpa only [zero_add] using hAE
  · exact exists_absolutelyContinuous_representative_of_weakDerivative P F l r hlt hP hF hw

end NumStability.Geometry.Manifold.RiemannianSegmentBoundaryMomentum
