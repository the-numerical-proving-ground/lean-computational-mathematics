import ComputationalMathematics.HDP.Scalar.LimitTheorems.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance

/-!
# Moments of independent centered real sums

Finite centered pairwise independent L2 families have additive second moments
and the exact first-absolute-moment bound. Measurable mutually independent
families with a common almost-everywhere absolute bound satisfy the same chain;
the required integrability follows from the bound, including for empty families.
-/
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NumStability.HDP.Probability.IndependentScalarMoments

/-- Output package only: actual integrability and the complete first/second
moment chain. This package is never a hypothesis of the generating helpers. -/
def MomentChain {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  (∀ i, Integrable (X i) μ ∧ Integrable (fun ω => (X i ω) ^ 2) μ) ∧
  Integrable (fun ω => ∑ i, X i ω) μ ∧
  Integrable (fun ω => |∑ i, X i ω|) μ ∧
  Integrable (fun ω => (∑ i, X i ω) ^ 2) μ ∧
  ((∫ ω, |∑ i, X i ω| ∂μ) ≤
    Real.sqrt (∫ ω, (∑ i, X i ω) ^ 2 ∂μ)) ∧
  ((∫ ω, (∑ i, X i ω) ^ 2 ∂μ) =
    ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ) ∧
  (Real.sqrt (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) =
    Real.sqrt (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ)) ∧
  ((∫ ω, |∑ i, X i ω| ∂μ) ≤
    Real.sqrt (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ))

/-- Exact second-moment identity for a finite, pairwise independent, centered
L2 family. No common distribution or positive-size assumption is needed. -/
theorem secondMoment_sum_eq_sum_secondMoments
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hCenter : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hIndep : Pairwise (fun i j => IndepFun (X i) (X j) μ)) :
    (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) =
      ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ := by
  have hSumLp : MemLp (fun ω => ∑ i, X i ω) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hX i)
  have hSumCenter : (∫ ω, ∑ i, X i ω ∂μ) = 0 := by
    rw [integral_finsetSum]
    · simp only [hCenter, Finset.sum_const_zero]
    · intro i _
      exact (hX i).integrable one_le_two
  have hSumFun : (fun ω => ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    simp only [Finset.sum_apply]
  calc
    (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) =
        variance (fun ω => ∑ i, X i ω) μ :=
      (variance_of_integral_eq_zero hSumLp.aemeasurable hSumCenter).symm
    _ = ∑ i, variance (X i) μ := by
      rw [hSumFun]
      exact NumStability.HDP.Scalar.LimitTheorems.independentVarianceSum hX hIndep
    _ = ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact variance_of_integral_eq_zero (hX i).aemeasurable (hCenter i)

/-- Full finite moment package from derived or assumed L2 data. Pairwise
independence suffices for this reusable mathematical helper. -/
theorem momentChain_of_memLp
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hCenter : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hIndep : Pairwise (fun i j => IndepFun (X i) (X j) μ)) :
    MomentChain μ X := by
  have hSumLp : MemLp (fun ω => ∑ i, X i ω) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hX i)
  have hAbs := NumStability.HDP.Scalar.LimitTheorems.expectedAbs_le_sqrt_secondMoment
    hSumLp
  have hSecond := secondMoment_sum_eq_sum_secondMoments μ X hX hCenter hIndep
  have hRoot := congrArg Real.sqrt hSecond
  refine ⟨?_, hSumLp.integrable one_le_two,
    (hSumLp.integrable one_le_two).abs, hSumLp.integrable_sq,
    hAbs, hSecond, hRoot, ?_⟩
  · intro i
    exact ⟨(hX i).integrable one_le_two, (hX i).integrable_sq⟩
  · calc
      (∫ ω, |∑ i, X i ω| ∂μ) ≤
          Real.sqrt (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) := hAbs
      _ = Real.sqrt (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ) := hRoot

/-- Source-compatible bounded family: actual mutual independence and actual
common a.e. absolute bound are retained, and L2 is derived internally.
The real bound K is unrestricted; the theorem also covers empty families. -/
theorem momentChain_of_ae_bound
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (K : ℝ)
    (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ)
    (hCenter : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ K) :
    MomentChain μ X := by
  have hX : ∀ i, MemLp (X i) 2 μ := by
    intro i
    exact MemLp.of_bound (hMeas i).aestronglyMeasurable K
      (by simpa only [Real.norm_eq_abs] using hBound i)
  exact momentChain_of_memLp μ X hX hCenter
    (fun i j hij => hIndep.indepFun hij)

end NumStability.HDP.Probability.IndependentScalarMoments
