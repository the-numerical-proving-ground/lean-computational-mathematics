import ComputationalMathematics.Geometry.Manifold.RiemannianIntegralFirstVariation
import ComputationalMathematics.Geometry.Manifold.RiemannianSegmentLocalEnergyMinimality
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Actual weak first-variation equation for the constructed metric segment

The actual metric segment supplies its local globally Lipschitz coordinates,
actual chart ball and competitor minimality through the proved producer.
Every smooth test supported in the interior of a compact time interval has
genuinely compact support and yields actual Lipschitz, endpoint-fixed,
small-parameter confined variations. At zero parameter, equality with the
segment holds as a genuine open-time germ, identifying the actual manifold
derivatives and energy integrals, not merely the point values. Thus the
literal variation energy integral has a genuine local minimum. The proved
actual dominated first variation and Fermat's theorem yield its derivative
zero and the integral weak Euler--Lagrange equation. Neither minimality,
first variation nor weak EL is a supplied geometry profile. All original
finite models including zero and degenerate intervals remain included.
This does not assert strong EL, smoothness of the clipped curve, a spray ODE
or a smooth minimizing-geodesic endpoint extension.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianSegmentWeakEulerLagrange

open BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianMetricSegmentAEDerivative RiemannianLipschitzCurveEnergy
open RiemannianSegmentLocalEnergyMinimality RiemannianCoordinateVariations
open RiemannianIntegralFirstVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Genuine local coordinates of the actual segment satisfy the literal
integral first-variation equation for every actual smooth interior-supported
test. The local-minimum and derivative-zero conclusions are derived. -/
theorem exists_local_weakEulerLagrange_coordinates (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (U : Set ℝ) (Q : ℝ → (ι → ℝ)) (K : ℝ≥0) (δ : ℝ),
      IsOpen U ∧ t₀ ∈ U ∧ U ⊆ Ioo (0 : ℝ) 1 ∧ LipschitzWith K Q ∧ 0 < δ ∧
      Metric.ball (Q t₀) δ ⊆ basisChartTarget e (segmentCurve g x y t₀) ∧
      (∀ s ∈ U, Q s ∈ Metric.ball (Q t₀) δ ∧
        basisInverseChart e (segmentCurve g x y t₀) (Q s) = segmentCurve g x y s) ∧
      ∀ (l r : ℝ), l ≤ r → Icc l r ⊆ U →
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
  obtain ⟨U, Q, K, δ, hU, htU, hU01, hQ, hδ, hBT, hrecover, hcompetitor⟩ :=
    exists_local_energy_minimizer_coordinates g e x y t₀ ht₀
  refine ⟨U, Q, K, δ, hU, htU, hU01, hQ, hδ, hBT, hrecover, ?_⟩
  intro l r hlr hsub φ hφ hsupp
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
    exact hcompetitor (variation Q φ ε) L hL l r hlr hsub
      (hconf ε heps) hleft hright
  obtain ⟨hi, hd⟩ := variation_actualEnergy_hasDerivAt g e a Q φ K hQ hφ
    (Q t₀) δ l r hBT hmap
  have hzero : (∫ t in Icc l r, firstVariationDensity g e a Q φ t) = 0 :=
    hmin.hasDerivAt_eq_zero hd
  refine ⟨hi, hmin, ?_, hzero⟩
  simpa only [hzero] using hd

end NumStability.Geometry.Manifold.RiemannianSegmentWeakEulerLagrange
