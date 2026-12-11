import ComputationalMathematics.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions
import ComputationalMathematics.Geometry.Manifold.RiemannianClosedGraphChainTesting

/-!
# Actual logarithm, reciprocal and Fisher tests on positive graph states

The actual compact scalar extensions internally
supply all ordinary smoothness/derivative data of the proved weak nonlinear
testing theorem. Both literal-product integrabilities are retained. Fisher is
the actual original-measure integral of the constructed metric Gamma divided
by the actual positive state, with its actual completed-gradient representation.
No reciprocal/entropy/Fisher evolution profile is supplied. Every original norm
and finite dimension, including zero, remains.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace NumStability.Geometry.Manifold.RiemannianClosedGraphPositiveTests

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyHilbert RiemannianLaplacianL2 RiemannianSmoothL2Core
open RiemannianGraphChartTestEquation RiemannianCompletedGradient
open RiemannianBoundedFieldMultiplier RiemannianSmoothCompositionEnergy
open RiemannianClosedGraphGamma RiemannianClosedGraphChainTesting
open NumStability.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- Actual logarithmic weak testing, with both literal-product integrabilities.
The logarithm extension and its global derivative bounds are constructed. -/
theorem closedGraphGamma_logarithm_testing
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    Integrable (fun p => closedGraphGamma g e u z hgraph a b hbound p / u p)
      (normalizedChartVolume g e) ∧
    Integrable (fun p => z p * Real.log (u p)) (normalizedChartVolume g e) ∧
    (∫ p, closedGraphGamma g e u z hgraph a b hbound p / u p ∂normalizedChartVolume g e) =
      -(∫ p, z p * Real.log (u p) ∂normalizedChartVolume g e) := by
  obtain ⟨K, hK, hb, L, hL⟩ := exists_derivative_bounds (logExtension a b)
    (logExtension_contDiff ha) (logExtension_hasCompactSupport ha)
  obtain ⟨hiL, hiR, htest⟩ := closedGraphGamma_composition_integral g e u z hgraph a b hbound
    (logExtension a b) (logExtension_contDiff ha) (logExtension_zero ha) K hK hb L hL
  have hleft : (fun p => deriv (logExtension a b) (u p) * closedGraphGamma g e u z hgraph a b hbound p)
      =ᵐ[normalizedChartVolume g e]
      (fun p => closedGraphGamma g e u z hgraph a b hbound p / u p) := by
    filter_upwards [hbound] with p hp
    rw [deriv_logExtension ha hp]
    simp only [div_eq_mul_inv]
    exact mul_comm _ _
  have hright : (fun p => z p * logExtension a b (u p)) =ᵐ[normalizedChartVolume g e]
      (fun p => z p * Real.log (u p)) := by
    filter_upwards [hbound] with p hp
    rw [(logExtension_germ ha hp).eq_of_nhds]
  refine ⟨hiL.congr hleft, hiR.congr hright, ?_⟩
  rwa [integral_congr_ae hleft, integral_congr_ae hright] at htest

/-- Actual reciprocal weak testing with the exact positive sign and both
literal-product integrabilities, derived from the actual inverse extension. -/
theorem closedGraphGamma_reciprocal_testing
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    Integrable (fun p => closedGraphGamma g e u z hgraph a b hbound p / (u p) ^ 2)
      (normalizedChartVolume g e) ∧
    Integrable (fun p => z p / u p) (normalizedChartVolume g e) ∧
    (∫ p, closedGraphGamma g e u z hgraph a b hbound p / (u p) ^ 2 ∂normalizedChartVolume g e) =
      ∫ p, z p / u p ∂normalizedChartVolume g e := by
  obtain ⟨K, hK, hb, L, hL⟩ := exists_derivative_bounds (inverseExtension a b)
    (inverseExtension_contDiff ha) (inverseExtension_hasCompactSupport ha)
  obtain ⟨hiL, hiR, htest⟩ := closedGraphGamma_composition_integral g e u z hgraph a b hbound
    (inverseExtension a b) (inverseExtension_contDiff ha) (inverseExtension_zero ha) K hK hb L hL
  have hleft : (fun p => deriv (inverseExtension a b) (u p) * closedGraphGamma g e u z hgraph a b hbound p)
      =ᵐ[normalizedChartVolume g e]
      (fun p => -(closedGraphGamma g e u z hgraph a b hbound p / (u p) ^ 2)) := by
    filter_upwards [hbound] with p hp
    rw [deriv_inverseExtension ha hp]
    simp only [div_eq_mul_inv]
    ring
  have hright : (fun p => z p * inverseExtension a b (u p)) =ᵐ[normalizedChartVolume g e]
      (fun p => z p / u p) := by
    filter_upwards [hbound] with p hp
    rw [(inverseExtension_germ ha hp).eq_of_nhds, div_eq_mul_inv]
  have hiNeg := hiL.congr hleft
  refine ⟨?_, hiR.congr hright, ?_⟩
  · exact integrable_fun_neg_iff.mp hiNeg
  · rw [integral_congr_ae hleft, integral_congr_ae hright, integral_neg] at htest
    exact neg_inj.mp htest

/-- The literal positive-state Fisher integral. Its positivity and regularity
hypotheses occur in the theorems, rather than being an evolution profile. -/
def fisherInformation
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) : ℝ :=
  ∫ p, closedGraphGamma g e u z hgraph a b hbound p / u p ∂normalizedChartVolume g e

/-- Actual nonnegative Gamma and actual positive denominators give Fisher
nonnegativity, including the zero-dimensional and constant-state cases. -/
theorem fisherInformation_nonneg
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    0 ≤ fisherInformation g e u z hgraph a b hbound := by
  apply integral_nonneg_of_ae
  filter_upwards [closedGraphGamma_nonneg g e u z hgraph a b hbound, hbound] with p hp hb
  exact div_nonneg hp (ha.trans_le hb.1).le

/-- The same actual Fisher integral is minus the logarithm/Laplacian product. -/
theorem fisherInformation_eq_logarithm_pairing
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    fisherInformation g e u z hgraph a b hbound =
      -(∫ p, z p * Real.log (u p) ∂normalizedChartVolume g e) :=
  (closedGraphGamma_logarithm_testing g e u z hgraph a b ha hbound).2.2

/-- Bounds do not affect the actual Fisher value, since the actual Gamma
class has already been proved independent of them. -/
theorem fisherInformation_independent_bounds
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b a' b' : ℝ)
    (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b)
    (hbound' : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a' b') :
    fisherInformation g e u z hgraph a b hbound = fisherInformation g e u z hgraph a' b' hbound' := by
  unfold fisherInformation
  rw [closedGraphGamma_independent_bounds g e u z hgraph a b a' b' hbound hbound']

/-- The inverse coefficient and its sharp AE bound are actual constructions;
the resulting Fisher pairing uses the SAME actual completed metric gradient.
No inverse class or field-action/Fisher identity is supplied by the caller. -/
theorem exists_fisher_inverse_coefficient
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    ∃ w : Lp ℝ 2 (normalizedChartVolume g e),
      (w : M → ℝ) =ᵐ[normalizedChartVolume g e] (fun p => (u p)⁻¹) ∧
      ∃ hw : (∀ᵐ p ∂normalizedChartVolume g e, |w p| ≤ a⁻¹),
        fisherInformation g e u z hgraph a b hbound =
          inner ℝ (boundedMultiplier g e a⁻¹ (inv_nonneg.mpr ha.le) w hw
            (completedGradient g e (graphEnergyLift g e u z)))
            (completedGradient g e (graphEnergyLift g e u z)) := by
  obtain ⟨K, hK, hb, L, hL⟩ := exists_derivative_bounds (inverseExtension a b)
    (inverseExtension_contDiff ha) (inverseExtension_hasCompactSupport ha)
  let w := compositionLp g e (inverseExtension a b) (inverseExtension_contDiff ha)
    (inverseExtension_zero ha) K hK hb u
  have hw : (w : M → ℝ) =ᵐ[normalizedChartVolume g e] (fun p => (u p)⁻¹) := by
    filter_upwards [compositionLp_coeFn g e (inverseExtension a b) (inverseExtension_contDiff ha)
      (inverseExtension_zero ha) K hK hb u, hbound] with p hp hu
    rw [hp]
    exact (inverseExtension_germ ha hu).eq_of_nhds
  have hwb : ∀ᵐ p ∂normalizedChartVolume g e, |w p| ≤ a⁻¹ := by
    filter_upwards [hw, hbound] with p hp hu
    rw [hp, abs_of_nonneg (inv_nonneg.mpr (ha.trans_le hu.1).le)]
    simpa only [one_div] using one_div_le_one_div_of_le ha hu.1
  refine ⟨w, hw, hwb, ?_⟩
  have he : (fun p => w p * closedGraphGamma g e u z hgraph a b hbound p)
      =ᵐ[normalizedChartVolume g e]
      (fun p => closedGraphGamma g e u z hgraph a b hbound p / u p) := by
    filter_upwards [hw] with p hp
    rw [hp, div_eq_mul_inv, mul_comm]
  exact (integral_congr_ae he).symm.trans
    (closedGraphGamma_bounded_integral g e u z hgraph a b hbound a⁻¹ (inv_nonneg.mpr ha.le) w hwb)

end NumStability.Geometry.Manifold.RiemannianClosedGraphPositiveTests
