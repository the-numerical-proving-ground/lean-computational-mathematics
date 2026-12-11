import ComputationalMathematics.Geometry.Manifold.RiemannianClosedGraphGamma
import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradientChain

/-!
# Actual nonlinear weak testing of bounded closed graph pairs

The actual completed gradient chain and the actual
constructed Gamma turn the actual closed-graph energy equation into genuine
nonlinear testing identities. Integrability of both literal products is derived.
This does not assert nonlinear Laplacian-domain closure or Fisher evolution.
Original norms and all finite dimensions including zero are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace NumStability.Geometry.Manifold.RiemannianClosedGraphChainTesting

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyHilbert RiemannianEnergyCoordinateWeakGradient
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear RiemannianSmoothL2Core
open RiemannianGraphChartTestEquation RiemannianCompletedGradient
open RiemannianBoundedFieldMultiplier RiemannianSmoothCompositionEnergy
open RiemannianCompletedGradientChain RiemannianClosedGraphGamma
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

/-- The actual completed nonlinear chain and the actual closed graph equation
prove the actual Gamma test identity, with ordinary scalar smoothness/derivative
bounds only. No nonlinear testing or Gamma identity is a supplied profile. -/
theorem closedGraphGamma_composition_pairing
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ)) :
    inner ℝ (derivativeLp g e φ L hL u) (closedGraphGamma g e u z hgraph A B hbound) =
      -inner ℝ z (compositionLp g e φ hφ hφ0 K hK hb u) := by
  let U := graphEnergyLift g e u z
  have hI : energyInclusion g e U = u := (graphEnergyLift_data g e u z hgraph).1
  have hweak := (graphEnergyLift_data g e u z hgraph).2
    (compositionEnergy g e φ hφ hφ0 K hK hb U)
  rw [completedGradient_composition g e φ hφ hφ0 K hK hb L hL U,
    compositionEnergy_image g e φ hφ hφ0 K hK hb U, hI] at hweak
  have hΓ := closedGraphGamma_bounded_test g e u z hgraph A B hbound K hK
    (derivativeLp g e φ L hL u) (derivativeLp_bound g e φ L hL K hb u)
  let V := completedGradient g e U
  let T := boundedMultiplier g e K hK (derivativeLp g e φ L hL u)
    (derivativeLp_bound g e φ L hL K hb u)
  have hs : inner ℝ (T V) V = inner ℝ V (T V) := (real_inner_comm (T V) V).symm
  exact hΓ.trans (hs.trans hweak)

/-- Literal nonlinear testing under the original normalized measure, with
BOTH product integrabilities supplied by the actual original-Lp2 classes.
Positive-interval logarithm/reciprocal extensions and Fisher evolution remain
subsequent obligations; none is silently inserted as a premise here. -/
theorem closedGraphGamma_composition_integral
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ)) :
    Integrable (fun p => deriv φ (u p) * closedGraphGamma g e u z hgraph A B hbound p)
      (normalizedChartVolume g e) ∧
    Integrable (fun p => z p * φ (u p)) (normalizedChartVolume g e) ∧
    (∫ p, deriv φ (u p) * closedGraphGamma g e u z hgraph A B hbound p
      ∂normalizedChartVolume g e) = -(∫ p, z p * φ (u p) ∂normalizedChartVolume g e) := by
  let G := closedGraphGamma g e u z hgraph A B hbound
  let d := derivativeLp g e φ L hL u
  let c := compositionLp g e φ hφ hφ0 K hK hb u
  have hleft : (fun p => inner ℝ (d p) (G p)) =ᵐ[normalizedChartVolume g e]
      (fun p => deriv φ (u p) * G p) := by
    filter_upwards [derivativeLp_readout g e φ L hL u] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    change G p * d p = _
    rw [hp, mul_comm]
  have hright : (fun p => inner ℝ (z p) (c p)) =ᵐ[normalizedChartVolume g e]
      (fun p => z p * φ (u p)) := by
    filter_upwards [compositionLp_coeFn g e φ hφ hφ0 K hK hb u] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    change c p * z p = _
    rw [hp, mul_comm]
  have hiL := (L2.integrable_inner (𝕜 := ℝ) d G).congr hleft
  have hiR := (L2.integrable_inner (𝕜 := ℝ) z c).congr hright
  have hLval : inner ℝ d G = ∫ p, deriv φ (u p) * G p ∂normalizedChartVolume g e :=
    (L2.inner_def d G).trans (integral_congr_ae hleft)
  have hRval : inner ℝ z c = ∫ p, z p * φ (u p) ∂normalizedChartVolume g e :=
    (L2.inner_def z c).trans (integral_congr_ae hright)
  refine ⟨hiL, hiR, ?_⟩
  rw [← hLval, ← hRval]
  exact closedGraphGamma_composition_pairing g e u z hgraph A B hbound φ hφ hφ0 K hK hb L hL

end NumStability.Geometry.Manifold.RiemannianClosedGraphChainTesting
