import ComputationalMathematics.Geometry.Manifold.RiemannianIntrinsicPsiTwo
import ComputationalMathematics.HDP.Scalar.SubGaussianDomination
import Mathlib.Probability.IdentDistrib

/-!
# Full-law intrinsic Riemannian concentration with the actual optimal norm

Every measurable realization with the actual FULL
canonical Riemannian probability law inherits genuine integrability, the
actual ordinary centered mean and the actual intrinsic exponential psi-two
bound. The real corrected Lipschitz infimum is attained internally. One closed
positive universal constant is fixed independently of all geometry and laws.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory ProbabilityTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwoLaw

open RiemannianIntrinsicPsiTwo RiemannianVolumeGluing RiemannianVolumeMass
open CanonicalRiemannianDistance FiniteModelUnitTangentCompactness
open NumStability.HDP.Scalar.SubGaussian NumStability.HDP.Metric.LipschitzConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [Nonempty M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [T3Space M] [PreconnectedSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ,E)) p)) {n : ℕ}
  (e : Module.Basis (Fin n) ℝ E)

local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- For EVERY measurable full-law realization, original intrinsic Lipschitz
control derives actual integrability, genuine sub-Gaussianity and the exact
sub-Gaussian bound with the nonnegative real optimal Lipschitz infimum. -/
theorem intrinsic_psiTwo_full_law {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (X : Ω → M) (hX : Measurable X)
    (hLaw : Measure.map X ν = normalizedChartVolume g e) (f : M → ℝ)
    (hne : letI : MetricSpace M := canonicalMetricSpace g; (nonnegativeAdmissible f).Nonempty)
    (hc : 0 < completedRicciLowerConstant g) :
    letI : MetricSpace M := canonicalMetricSpace g
    Integrable (fun o => f (X o)) ν ∧
      IsSubGaussian ν (fun o => f (X o)-∫ a, f (X a) ∂ν) ∧
      PsiTwoNorm ν (fun o => f (X o)-∫ a, f (X a) ∂ν) ≤
        ENNReal.ofReal (intrinsicPsiTwoConstant*sInf (nonnegativeAdmissible f)/
          Real.sqrt (completedRicciLowerConstant g)) := by
  let : MetricSpace M := canonicalMetricSpace g
  have hopt := sInf_mem_nonnegativeAdmissible f hne
  have hLip : LipschitzWith (⟨sInf (nonnegativeAdmissible f),hopt.1⟩ : ℝ≥0) f :=
    (mem_nonnegativeAdmissible_iff_lipschitzWith f _ hopt.1).mp hopt
  have hf : Measurable f := hLip.continuous.measurable
  have hCAN := psiTwoNorm_intrinsic_optimal g e f hne hc
  have hID : IdentDistrib X (id : M → M) ν (normalizedChartVolume g e) :=
    ⟨hX.aemeasurable,aemeasurable_id,by simpa only [Measure.map_id] using hLaw⟩
  have hIf : IdentDistrib (f ∘ X) f ν (normalizedChartVolume g e) := by
    simpa only [Function.comp_id] using hID.comp hf
  have hm : (∫ o, f (X o) ∂ν) = (∫ p, f p ∂normalizedChartVolume g e) := hIf.integral_eq
  let Y : M → ℝ := fun p => f p-∫ q, f q ∂normalizedChartVolume g e
  have hY : Measurable Y := hf.sub measurable_const
  have hIY : IdentDistrib (Y ∘ X) Y ν (normalizedChartVolume g e) := by
    simpa only [Function.comp_id] using hID.comp hY
  let η := Measure.map Y (normalizedChartVolume g e)
  have hYL : HasLaw Y η (normalizedChartVolume g e) := ⟨hY.aemeasurable,rfl⟩
  have hXL : HasLaw (Y ∘ X) η ν := hIY.symm.hasLaw hYL
  have heq := psiTwoNorm_eq_of_sameLaw (hY.comp hX) hY hXL hYL
  have hB : PsiTwoNorm ν (fun o => f (X o)-∫ a, f (X a) ∂ν) ≤
      ENNReal.ofReal (intrinsicPsiTwoConstant*sInf (nonnegativeAdmissible f)/
        Real.sqrt (completedRicciLowerConstant g)) := by
    rw [hm]
    exact heq.le.trans hCAN.2
  exact ⟨hIf.integrable_iff.mpr hCAN.1,
    isSubGaussian_iff_psiTwoNorm_finite.mpr (hB.trans_lt ENNReal.ofReal_lt_top),hB⟩

end NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwoLaw
