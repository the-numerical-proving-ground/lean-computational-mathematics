import ComputationalMathematics.Geometry.Manifold.RiemannianIntrinsicExponentialConcentration
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import ComputationalMathematics.HDP.Metric.LipschitzConstants

/-!
# Actual intrinsic psi-two concentration with the true optimal Lipschitz norm

Actual constructed intrinsic exponential concentration
implies the actual exponential psi-two gauge bound, including zero variance.
The constant is a closed positive real independent of every geometric and
probabilistic input. The corrected real nonnegative Lipschitz infimum is the
literal attained infimum, not a supplied or proxy optimal constant.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory ProbabilityTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwo

open NumStability.HDP.Scalar.SubGaussian NumStability.HDP.Metric.LipschitzConstants

/-- One fixed universal constant, chosen independently of all source data. -/
def intrinsicPsiTwoConstant : ℝ := 9*(4096*Real.exp 1)

theorem intrinsicPsiTwoConstant_pos : 0 < intrinsicPsiTwoConstant := by
  unfold intrinsicPsiTwoConstant
  positivity

private theorem psiTwo_le_of_proxy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (v : ℝ≥0) (hSG : HasSubgaussianMGF X v μ) :
    PsiTwoNorm μ X ≤ ENNReal.ofReal ((4096*Real.exp 1)*Real.sqrt (v : ℝ)) := by
  by_cases hv : v = 0
  · subst v
    have hzero : X =ᵐ[μ] (fun _ => 0) := hSG.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hz := (psiTwoGauge_eq_zero_iff_ae_eq_zero hX).mpr hzero
    change PsiTwoGauge μ X ≤ _
    rw [hz]
    exact bot_le
  · have hvpos : 0 < v := pos_iff_ne_zero.mpr hv
    have hS : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hvpos
    have hB : ∀ t : ℝ, Integrable (fun o => Real.exp (t*X o)) μ ∧
        (∫ o, Real.exp (t*X o) ∂μ) ≤ Real.exp ((Real.sqrt (v : ℝ))^2*t^2) := by
      intro t
      refine ⟨hSG.integrable_exp_mul t, ?_⟩
      have ht := hSG.mgf_le t
      change (∫ o, Real.exp (t*X o) ∂μ) ≤ Real.exp ((v : ℝ)*t^2/2) at ht
      apply ht.trans
      apply Real.exp_le_exp.mpr
      rw [Real.sq_sqrt v.coe_nonneg]
      nlinarith [mul_nonneg v.coe_nonneg (sq_nonneg t)]
    have hm : (∫ o, X o ∂μ) = 0 := mgfBoundForcesMeanZero hSG.integrable hB
    exact psiTwoGauge_le_of_property .linearMGF hS ⟨hX,hS,hSG.integrable,hm,hB⟩

open RiemannianIntrinsicExponentialConcentration
open RiemannianVolumeGluing RiemannianVolumeMass CanonicalRiemannianDistance
open FiniteModelUnitTangentCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [Nonempty M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [T3Space M] [PreconnectedSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ,E)) p)) {n : ℕ}
  (e : Module.Basis (Fin n) ℝ E)

local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- Every original intrinsic K-Lipschitz function has the actual centered
psi-two bound with a single universal constant and actual sqrt(c) denominator. -/
theorem psiTwoNorm_intrinsic_le (f : M → ℝ) (K : ℝ≥0)
    (hLip : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith K f)
    (hc : 0 < completedRicciLowerConstant g) :
    PsiTwoNorm (normalizedChartVolume g e)
      (fun p => f p-∫ q, f q ∂normalizedChartVolume g e) ≤
      ENNReal.ofReal (intrinsicPsiTwoConstant*(K : ℝ)/Real.sqrt (completedRicciLowerConstant g)) := by
  let : MetricSpace M := canonicalMetricSpace g
  let v : ℝ≥0 := ⟨(9*(K : ℝ))^2/completedRicciLowerConstant g, div_nonneg (sq_nonneg _) hc.le⟩
  have hX : Measurable (fun p => f p-∫ q, f q ∂normalizedChartVolume g e) :=
    hLip.continuous.measurable.sub measurable_const
  have hb := psiTwo_le_of_proxy (normalizedChartVolume g e) _ hX v
    (hasSubgaussianMGF_intrinsic g e f K hLip hc)
  have hs : Real.sqrt (v : ℝ) = 9*(K : ℝ)/Real.sqrt (completedRicciLowerConstant g) := by
    change Real.sqrt ((9*(K : ℝ))^2/completedRicciLowerConstant g) = _
    rw [Real.sqrt_div (sq_nonneg (9*(K : ℝ))), Real.sqrt_sq (by positivity)]
  have he : (4096*Real.exp 1)*Real.sqrt (v : ℝ) =
      intrinsicPsiTwoConstant*(K : ℝ)/Real.sqrt (completedRicciLowerConstant g) := by
    rw [hs]
    dsimp only [intrinsicPsiTwoConstant]
    ring
  exact hb.trans_eq (congrArg ENNReal.ofReal he)

/-- Integrability and the sub-Gaussian bound use the real nonnegative
Lipschitz infimum; its attained value is proved, not assumed. -/
theorem psiTwoNorm_intrinsic_optimal (f : M → ℝ)
    (hne : letI : MetricSpace M := canonicalMetricSpace g; (nonnegativeAdmissible f).Nonempty)
    (hc : 0 < completedRicciLowerConstant g) :
    letI : MetricSpace M := canonicalMetricSpace g
    Integrable f (normalizedChartVolume g e) ∧
      PsiTwoNorm (normalizedChartVolume g e)
        (fun p => f p-∫ q, f q ∂normalizedChartVolume g e) ≤
        ENNReal.ofReal (intrinsicPsiTwoConstant*sInf (nonnegativeAdmissible f)/
          Real.sqrt (completedRicciLowerConstant g)) := by
  let : MetricSpace M := canonicalMetricSpace g
  have hopt := sInf_mem_nonnegativeAdmissible f hne
  let K : ℝ≥0 := ⟨sInf (nonnegativeAdmissible f),hopt.1⟩
  have hLip : LipschitzWith K f :=
    (mem_nonnegativeAdmissible_iff_lipschitzWith f _ hopt.1).mp hopt
  refine ⟨hLip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  exact psiTwoNorm_intrinsic_le g e f K hLip hc

end NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwo
