import ComputationalMathematics.Geometry.Manifold.RiemannianGraphChartTestEquation
import ComputationalMathematics.Analysis.Geometry.CoordinateCoefficientRegularity
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Compact actual chart-flux tests and the first-order graph equation

Actual local metric smoothness and positivity produce globally smooth compact
scalar tests (rho G^{-1})_ij partial_i psi. Outside the true scalar support,
its derivative has a genuine zero germ, so no global coefficient extension is
assumed. Actual inverse-Gram symmetry identifies their finite sums with the
components of the literal metric flux. The actual closed-graph chart source
equation and actual energy-coordinate readout IBP then derive the first-order
weak equation with the SAME u,z and U=I*(u-z).

No compact flux extension, weak-gradient, H1, weak-PDE, integrability, smoothing
or desired convergence profile is a premise. The ordinary outer cutoff theta
is smooth compact inside the actual chart and equals one on the test support.
No indicator is differentiated. Original E/Pi/Haar/Lp/energy norms, dimension
zero, disconnected/nonorientable geometry and all curvature signs remain.
The literal F_chi L2 construction/product IBP and bounded interval-preserving
graph approximation are still subsequent obligations, as are Fisher and LSI.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.RiemannianGraphChartFluxEquation

open BasisChartCoordinates BasisChartDifferentialTransport RiemannianChartWeakEquation
open RiemannianGraphChartTestEquation RiemannianEnergyCoordinateWeakGradient
open RiemannianEnergyHilbert RiemannianLaplacianL2 RiemannianVolumeGluing
open RiemannianSmoothL2Core
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.CoordinateCoefficientRegularity
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.EuclideanWeightedDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

/-- A literal actual compact-test coefficient, not a supplied smooth extension. -/
def fluxTestCoefficient (a : M) (ψ : (Fin n → ℝ) → ℝ) (i j : Fin n)
    (q : Fin n → ℝ) : ℝ :=
  (metricDensity (basisCoordinateMetric g e a) q *
      (basisCoordinateMetric g e a q)⁻¹ i j) * fderiv ℝ ψ q (Pi.single i 1)

private theorem fluxCoefficient_zero_off_support (a : M) (ψ : (Fin n → ℝ) → ℝ)
    (i j : Fin n) (q : Fin n → ℝ) (hq : q ∉ tsupport ψ) :
    fluxTestCoefficient g e a ψ i j q = 0 := by
  unfold fluxTestCoefficient
  rw [fderiv_of_notMem_tsupport ℝ hq, zero_apply, mul_zero]

private theorem fluxCoefficient_tsupport_subset (a : M) (ψ : (Fin n → ℝ) → ℝ)
    (i j : Fin n) : tsupport (fluxTestCoefficient g e a ψ i j) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro q hq
  by_contra hn
  exact hq (fluxCoefficient_zero_off_support g e a ψ i j q hn)

/-- Every individual density/inverse-Gram flux coefficient times the actual
test derivative is globally C-infinity, compact and supported in that test.
All regularity follows from the actual local metric and actual zero germs. -/
theorem chart_flux_coefficients_regular (a : M) (ψ : (Fin n → ℝ) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ basisChartTarget e a) (i j : Fin n) :
    ContDiff ℝ ∞ (fluxTestCoefficient g e a ψ i j) ∧
      HasCompactSupport (fluxTestCoefficient g e a ψ i j) ∧
      tsupport (fluxTestCoefficient g e a ψ i j) ⊆ tsupport ψ := by
  let S := basisChartTarget e a
  let G := basisCoordinateMetric g e a
  have hS : IsOpen S := basisChartTarget_isOpen e a
  have hG : ContDiffOn ℝ ∞ G S := basisCoordinateMetric_contDiffOn g e a
  have hpos : ∀ q ∈ S, (G q).PosDef := basisCoordinateMetric_posDef g e a
  have hρ : ContDiffOn ℝ ∞ (metricDensity G) S := sqrt_det_contDiffOn G S hG hpos
  have hD : ContDiff ℝ ∞ (fun q => fderiv ℝ ψ q (Pi.single i 1)) :=
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hlocal : ContDiffOn ℝ ∞ (fluxTestCoefficient g e a ψ i j) S :=
    (hρ.mul (inverse_metric_entry_contDiffOn G S hG hpos i j)).mul hD.contDiffOn
  have hs := fluxCoefficient_tsupport_subset g e a ψ i j
  have hglobal : ContDiff ℝ ∞ (fluxTestCoefficient g e a ψ i j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ tsupport ψ
    · exact hlocal.contDiffAt (hS.mem_nhds (hsψ hq))
    · have hn : q ∉ tsupport (fluxTestCoefficient g e a ψ i j) := fun h => hq (hs h)
      exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hn)
  exact ⟨hglobal, hcψ.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

private theorem flux_row_eq_sum (a : M) (ψ : (Fin n → ℝ) → ℝ)
    (hsψ : tsupport ψ ⊆ basisChartTarget e a) (j : Fin n) (q : Fin n → ℝ) :
    metricFlux (basisCoordinateMetric g e a) ψ q j =
      ∑ i, fluxTestCoefficient g e a ψ i j q := by
  let G := basisCoordinateMetric g e a
  by_cases hq : q ∈ basisChartTarget e a
  · have hsym : (G q).IsSymm := by
      change (G q).transpose = G q
      have h := (basisCoordinateMetric_posDef g e a q hq).isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [metricFlux_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t : ℝ => (metricDensity G q * t) *
      fderiv ℝ ψ q (Pi.single i 1)) (hsym.inv.apply i j)
  · have hn : q ∉ tsupport ψ := fun h => hq (hsψ h)
    have hgrad : metricGradient G ψ q = 0 :=
      NumStability.Analysis.Geometry.CoordinateLaplacianGreen.metricGradient_eq_zero_of_notMem_tsupport
        G ψ q hn
    have hFzero : metricFlux (basisCoordinateMetric g e a) ψ q j = 0 := by
      change metricDensity G q * (metricGradient G ψ q j) = 0
      rw [hgrad]
      exact mul_zero _
    rw [hFzero]
    symm
    exact Finset.sum_eq_zero (fun i _ => fluxCoefficient_zero_off_support g e a ψ i j q hn)

private theorem flux_component_support (a : M) (ψ : (Fin n → ℝ) → ℝ)
    (j : Fin n) :
    tsupport (fun q => metricFlux (basisCoordinateMetric g e a) ψ q j) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro q hq
  by_contra hn
  have hg := NumStability.Analysis.Geometry.CoordinateLaplacianGreen.metricGradient_eq_zero_of_notMem_tsupport
    (basisCoordinateMetric g e a) ψ q hn
  exact hq (by simp only [metricFlux, hg, smul_zero, Pi.zero_apply])

private theorem flux_smooth (a : M) (ψ : (Fin n → ℝ) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ basisChartTarget e a) :
    ContDiff ℝ ∞ (metricFlux (basisCoordinateMetric g e a) ψ) := by
  apply contDiff_pi.mpr
  intro j
  have he : (fun q => metricFlux (basisCoordinateMetric g e a) ψ q j) =
      fun q => ∑ i, fluxTestCoefficient g e a ψ i j q :=
    funext (flux_row_eq_sum g e a ψ hsψ j)
  rw [he]
  apply ContDiff.sum
  intro i _
  exact (chart_flux_coefficients_regular g e a ψ hψ hcψ hsψ i j).1

private theorem coordinate_component_derivative (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ContDiff ℝ ∞ F) (j : Fin n) (q : Fin n → ℝ) :
    fderiv ℝ (fun y => F y j) q (Pi.single j 1) =
      (fderiv ℝ F q (Pi.single j 1)) j := by
  let evalCoordinate : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hd : HasFDerivAt (fun y => F y j)
      (evalCoordinate.comp (fderiv ℝ F q)) q :=
    (evalCoordinate.hasFDerivAt (x := F q)).comp q
      ((hF.differentiable (by simp)) q).hasFDerivAt
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hd.fderiv

private theorem divergence_coordinate_sum (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ContDiff ℝ ∞ F) (q : Fin n → ℝ) :
    divergence F q = ∑ j, fderiv ℝ (fun y => F y j) q (Pi.single j 1) := by
  calc
    _ = ∑ j, (fderiv ℝ F q (Pi.single j 1)) j := by
      change LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ F q).toLinearMap = _
      rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
        Pi.basisFun_apply, Pi.basisFun_repr, ContinuousLinearMap.coe_coe]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (coordinate_component_derivative F hF j q).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem haar_test_product_integrable
    (w : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hcf : HasCompactSupport f) :
    Integrable (fun q => w q * f q) (Pi.basisFun ℝ (Fin n)).addHaar := by
  simpa only [smul_eq_mul, mul_comm] using
    ((Lp.memLp w).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hf hcf

/-- Actual first-order weak source equation for the SAME closed graph pair.
The coefficient is the actual rho times inverse Gram. Every compact flux test
and integrability is derived; the actual energy readouts supply the derivatives.
No first-order weak-PDE, H1, coefficient extension or regularity premise occurs. -/
theorem graph_chart_first_order_equation
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (θ : (Fin n → ℝ) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ basisChartTarget e a)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ basisChartTarget e a)
    (hθone : ∀ q ∈ tsupport ψ, θ q = 1) :
    let U := graphEnergyLift g e u z
    let V := fun j => readout g e a θ hθ hcθ hsθ (some j) U
    (∀ i j, Integrable (fun q =>
      (metricDensity (basisCoordinateMetric g e a) q *
        (basisCoordinateMetric g e a q)⁻¹ i j) * V j q *
          fderiv ℝ ψ q (Pi.single i 1)) (Pi.basisFun ℝ (Fin n)).addHaar) ∧
    -(∑ j, ∑ i, ∫ q,
      (metricDensity (basisCoordinateMetric g e a) q *
        (basisCoordinateMetric g e a q)⁻¹ i j) * V j q *
          fderiv ℝ ψ q (Pi.single i 1) ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
    ∫ q in basisChartTarget e a, z (basisInverseChart e a q) *
      (metricDensity (basisCoordinateMetric g e a) q * ψ q)
      ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let G := basisCoordinateMetric g e a
  let F := metricFlux G ψ
  let U : energyHilbert g e := graphEnergyLift g e u z
  let W : Lp ℝ 2 μ := readout g e a θ hθ hcθ hsθ none U
  let V : Fin n → Lp ℝ 2 μ := fun j => readout g e a θ hθ hcθ hsθ (some j) U
  have hcoord := RiemannianGraphChartTestEquation.graph_coordinate_readouts
    (E := E) (M := M) (n := n) g e u z hgraph a θ hθ hcθ hsθ
  have hW : (W : (Fin n → ℝ) → ℝ) =ᵐ[μ]
      fun q => θ q * u (basisInverseChart e a q) := hcoord.1
  have hF : ContDiff ℝ ∞ F := flux_smooth g e a ψ hψ hcψ hsψ
  have hFc (j : Fin n) : HasCompactSupport (fun q => F q j) :=
    hcψ.of_isClosed_subset (isClosed_tsupport _) (flux_component_support g e a ψ j)
  have hFj (j : Fin n) : ContDiff ℝ ∞ (fun q => F q j) := contDiff_pi.mp hF j
  have hzero : ∀ q, q ∉ tsupport ψ → divergence F q = 0 := by
    intro q hq
    rw [divergence_coordinate_sum F hF q]
    apply Finset.sum_eq_zero
    intro j _
    have hj : q ∉ tsupport (fun y => F y j) :=
      fun h => hq (flux_component_support g e a ψ j h)
    rw [fderiv_of_notMem_tsupport ℝ hj, zero_apply]
  have hIW (j : Fin n) : Integrable
      (fun q => W q * fderiv ℝ (fun y => F y j) q (Pi.single j 1)) μ :=
    haar_test_product_integrable W _
      (((hFj j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hFc j).fderiv_apply ℝ (Pi.single j 1))
  have hIBP : (∫ q, W q * divergence F q ∂μ) =
      -(∑ j, ∫ q, V j q * F q j ∂μ) := by
    have he : (fun q => W q * divergence F q) =
        fun q => ∑ j, W q * fderiv ℝ (fun y => F y j) q (Pi.single j 1) := by
      funext q
      rw [divergence_coordinate_sum F hF q, Finset.mul_sum]
    rw [he, integral_finsetSum Finset.univ (fun j _ => hIW j)]
    have heach (j : Fin n) :
        (∫ q, W q * fderiv ℝ (fun y => F y j) q (Pi.single j 1) ∂μ) =
        -(∫ q, V j q * F q j ∂μ) :=
      hcoord.2 j (fun q => F q j) (hFj j) (hFc j)
    simp_rw [heach]
    simp only [Finset.sum_neg_distrib]
  have heW : (fun q => W q * divergence F q) =ᵐ[μ]
      fun q => u (basisInverseChart e a q) * divergence F q := by
    filter_upwards [hW] with q hq
    rw [hq]
    by_cases hs : q ∈ tsupport ψ
    · rw [hθone q hs, one_mul]
    · rw [hzero q hs, mul_zero, mul_zero]
  have hsupported : (∫ q, u (basisInverseChart e a q) * divergence F q ∂μ) =
      ∫ q in basisChartTarget e a, u (basisInverseChart e a q) * divergence F q ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    have hn : q ∉ tsupport ψ := fun h => hq (hsψ h)
    rw [hzero q hn, mul_zero]
  have hsource := RiemannianGraphChartTestEquation.graph_chart_test_equation
    (E := E) (M := M) (n := n) g e u z hgraph a ψ hψ hcψ hsψ
  have hflux : -(∑ j, ∫ q, V j q * F q j ∂μ) =
      ∫ q in basisChartTarget e a, z (basisInverseChart e a q) *
        (metricDensity G q * ψ q) ∂μ :=
    hIBP.symm.trans ((integral_congr_ae heW).trans (hsupported.trans hsource.2.2))
  have hIcoeff (i j : Fin n) : Integrable
      (fun q => V j q * fluxTestCoefficient g e a ψ i j q) μ :=
    haar_test_product_integrable (V j) _
      (chart_flux_coefficients_regular g e a ψ hψ hcψ hsψ i j).1.continuous
      (chart_flux_coefficients_regular g e a ψ hψ hcψ hsψ i j).2.1
  have hIactual (i j : Fin n) : Integrable (fun q =>
      (metricDensity G q * (G q)⁻¹ i j) * V j q *
        fderiv ℝ ψ q (Pi.single i 1)) μ := by
    apply (hIcoeff i j).congr
    exact Eventually.of_forall (fun q => by unfold fluxTestCoefficient; ring)
  have hFrow (j : Fin n) (q : Fin n → ℝ) :
      F q j = ∑ i, fluxTestCoefficient g e a ψ i j q :=
    flux_row_eq_sum g e a ψ hsψ j q
  have hintegral (j : Fin n) : (∫ q, V j q * F q j ∂μ) =
      ∑ i, ∫ q, (metricDensity G q * (G q)⁻¹ i j) * V j q *
        fderiv ℝ ψ q (Pi.single i 1) ∂μ := by
    calc
      _ = ∫ q, ∑ i, V j q * fluxTestCoefficient g e a ψ i j q ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun q => by
          change V j q * F q j = ∑ i, V j q * fluxTestCoefficient g e a ψ i j q
          rw [hFrow j q, Finset.mul_sum])
      _ = ∑ i, ∫ q, V j q * fluxTestCoefficient g e a ψ i j q ∂μ :=
        integral_finsetSum Finset.univ (fun i _ => hIcoeff i j)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        exact Eventually.of_forall (fun q => by unfold fluxTestCoefficient; ring)
  refine ⟨hIactual, ?_⟩
  simpa only [hintegral] using hflux

end NumStability.Geometry.Manifold.RiemannianGraphChartFluxEquation
