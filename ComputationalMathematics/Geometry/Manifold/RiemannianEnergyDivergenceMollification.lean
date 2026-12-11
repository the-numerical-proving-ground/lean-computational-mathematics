import ComputationalMathematics.Analysis.PartialDifferentialEquations.DivergenceMollifierCommutator
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyCoordinateWeakGradient

/-!
# Actual energy-coordinate divergence mollification

The actual completion readouts, derived from smooth-core energy density and
original Haar integration by parts, discharge every weak-gradient premise of
the generic analytic leaf. Their value is the genuine cutoff times the SAME
energy inclusion. There is no caller weak-gradient, H1, distributional-limit,
regularity or commutator profile. The literal globally smooth coefficient
extensions and the kernel retain ordinary smoothness/compactness/unit-mass
hypotheses; constructing those extensions from actual chart coefficients and
the actual cutoff PDE remains a subsequent obligation. No indicator derivative
or arbitrary chosen Lp representative is declared smooth.

The original E/Pi/Haar/Lp/energy norms, finite dimension zero, compact and
nonorientable geometry are retained. This does not yet construct interval-
preserving global graph-core approximants or prove reciprocal/Fisher closure.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators

namespace NumStability.Geometry.Manifold.RiemannianEnergyDivergenceMollification

open RiemannianEnergyCoordinateWeakGradient RiemannianEnergyHilbert
open RiemannianLaplacianL2 BasisChartCoordinates BasisChartDifferentialTransport
open NumStability.Analysis.PartialDifferentialEquations
open DivergenceMollifierCommutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- An actual original-Haar-L2 residual sequence for the genuine localized
energy inclusion, with its exact distributional/classical readout and strong
zero. Every weak coordinate derivative identity is derived from the actual
energy readout; no such identity is a caller premise. -/
theorem actual_coordinate_residual (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (U : energyHilbert g e)
    (A : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hcA : ∀ i j, HasCompactSupport (A i j))
    (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ z, 0 ≤ κ z) (hκ1 : (∫ z, κ z ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let W := readout g e a χ hχ hcχ hs none U
    let V := fun j => readout g e a χ hχ hcχ hs (some j) U
    (W : (Fin n → ℝ) → ℝ) =ᵐ[μ]
        (fun z => χ z * energyInclusion g e U (basisInverseChart e a z)) ∧
    (∀ k x, mollify μ (HaarMollificationL2.kernel κ k) W x =
      ∫ y, (χ y * energyInclusion g e U (basisInverseChart e a y)) *
        HaarMollificationL2.kernel κ k (x - y) ∂μ) ∧
    ∃ R : ℕ → Lp ℝ 2 μ,
      (∀ k, (R k : (Fin n → ℝ) → ℝ) =ᵐ[μ] fun x =>
        divergenceOperator A (fun j => Pi.single j 1)
          (mollify μ (HaarMollificationL2.kernel κ k) W) x -
        weakFlux μ A (fun j => Pi.single j 1) V
          (fun y => HaarMollificationL2.kernel κ k (x - y))) ∧
      Tendsto R atTop (𝓝 0) := by
  dsimp only
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let W := readout g e a χ hχ hcχ hs none U
  let V := fun j => readout g e a χ hχ hcχ hs (some j) U
  have hV : ∀ j, WeakDerivative μ W (V j) (Pi.single j 1) := by
    intro j ψ hψ hcψ
    exact readout_weak_derivative g e a χ hχ hcχ hs j U ψ hψ hcψ
  refine ⟨value_readout_ae g e a χ hχ hcχ hs U, ?_,
    (fun k => residualClass μ κ hκ hcκ hκ0 hκ1 A hA hcA
      (fun j => Pi.single j 1) k V), ?_, ?_⟩
  · intro k x
    apply integral_congr_ae
    filter_upwards [value_readout_ae g e a χ hχ hcχ hs U] with y hy
    change W y * HaarMollificationL2.kernel κ k (x - y) = _
    change W y = χ y * energyInclusion g e U (basisInverseChart e a y) at hy
    rw [hy]
  · intro k
    exact residualClass_ae μ κ hκ hcκ hκ0 hκ1 A hA hcA
      (fun j => Pi.single j 1) W V hV k
  · exact residualClass_tendsto_zero μ κ hκ hcκ hκ0 hκ1 A hA hcA
      (fun j => Pi.single j 1) V

end NumStability.Geometry.Manifold.RiemannianEnergyDivergenceMollification
