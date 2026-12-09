import ComputationalMathematics.HDP.Scalar.LimitTheorems
import ComputationalMathematics.Source.Probability.GaussianLaws.StandardNormal.Contract
import ComputationalMathematics.Source.Probability.LimitTheorems.StandardizedSum.Contract

/-!
# Contract: HDP convergence in distribution

Source-facing wrapper for the weak-convergence notion for real random


`NumStability.HDP.Scalar.LimitTheorems`; this module only exposes the stable
source-facing name.
-/

/-!
# Convergence-in-distribution contract

Stable source-facing alias for the convergence-in-distribution definition used

-/

namespace NumStability.HDP.Contract

open MeasureTheory
open ProbabilityTheory

/-- 's weak-convergence definition for real random variables. -/
noncomputable def convergence_in_distribution
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (l : Filter ι) (Z : Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ) : Prop :=
  NumStability.HDP.Scalar.LimitTheorems.convergenceInDistribution μ X l Z hX hZ

/--
The literal pointwise-CDF criterion. This is kept
separate from weak convergence because the two notions agree in this form only
at continuity points of the limiting CDF.
-/
noncomputable def convergence_in_distribution_pointwise_cdf
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (l : Filter ι) (Z : Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ) : Prop :=
  ∀ t : ℝ, Filter.Tendsto
    (fun i ↦
      NumStability.HDP.Scalar.LimitTheorems.probabilityLaw (X i) (hX i) (Set.Iic t))
    l
    (nhds
      (NumStability.HDP.Scalar.LimitTheorems.probabilityLaw Z hZ (Set.Iic t)))

/-- The literal printed CDF criterion, exposed as a theorem-level audit surface. -/
theorem convergence_in_distribution_pointwise_cdf_spec
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (l : Filter ι) (Z : Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ) :
    convergence_in_distribution_pointwise_cdf μ X l Z hX hZ ↔
      ∀ t : ℝ, Filter.Tendsto
        (fun i ↦
          NumStability.HDP.Scalar.LimitTheorems.probabilityLaw (X i) (hX i) (Set.Iic t))
        l
        (nhds
          (NumStability.HDP.Scalar.LimitTheorems.probabilityLaw Z hZ (Set.Iic t))) :=
  Iff.rfl

/--
Weak convergence gives CDF convergence at a threshold where the limiting law
has no atom.  The missing singleton hypothesis is the standard
continuity-point qualification omitted by the printed prose.
-/
theorem convergence_in_distribution_cdf_at_continuity_point
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (l : Filter ι) (Z : Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ)
    (hweak : convergence_in_distribution μ X l Z hX hZ)
    (t : ℝ)
    (ht : NumStability.HDP.Scalar.LimitTheorems.probabilityLaw Z hZ {t} = 0) :
    Filter.Tendsto
      (fun i ↦
        NumStability.HDP.Scalar.LimitTheorems.probabilityLaw (X i) (hX i) (Set.Iic t))
      l
      (nhds
        (NumStability.HDP.Scalar.LimitTheorems.probabilityLaw Z hZ (Set.Iic t))) := by
  apply MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak
  simpa only [frontier_Iic] using ht

/-- Weak convergence to an atomless law satisfies the statement all-threshold CDF criterion. -/
theorem convergence_in_distribution_pointwise_cdf_of_no_atoms
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (l : Filter ι) (Z : Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ)
    (hweak : convergence_in_distribution μ X l Z hX hZ)
    (hnoAtoms : ∀ t : ℝ,
      NumStability.HDP.Scalar.LimitTheorems.probabilityLaw Z hZ {t} = 0) :
    convergence_in_distribution_pointwise_cdf
      μ X l Z hX hZ := by
  intro t
  exact convergence_in_distribution_cdf_at_continuity_point
    μ X l Z hX hZ hweak t (hnoAtoms t)

/-!
The source-specific boundary below retains the generic reusable definitions
above, but restores the exact context inherited: iid
finite-variance variables, the positive standard deviation, the normalized
sums, natural-number convergence to infinity, and the standard-normal limit.
-/

/--
The literal pointwise-CDF meaning of convergence in distribution for the
normalized sums in. The source omits the usual continuity-point
qualification; this declaration intentionally preserves that printed wording.
-/
noncomputable def
    convergence_in_distribution_normalized_sum_pointwise_cdf
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (m σ : ℝ)
    (_hσ : 0 < σ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (_hIndep : ProbabilityTheory.iIndepFun X μ)
    (_hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (_hMean : ∫ ω, X 0 ω ∂μ = m)
    (_hVariance : Var[X 0; μ] = σ ^ 2) : Prop :=
  ∀ t : ℝ, Filter.Tendsto
    (fun N : ℕ ↦
      NumStability.HDP.Scalar.LimitTheorems.probabilityLaw
        (centered_normalized_partial_sum X m σ (N + 1))
        (zn_aemeasurable μ X m σ (N + 1)
          (fun i ↦ (hX i).aemeasurable))
        (Set.Iic t))
    Filter.atTop
    (nhds (standard_normal_probability (Set.Iic t)))

/-- The exact source-specific pointwise-CDF criterion as a theorem audit surface. -/
theorem
    convergence_in_distribution_normalized_sum_pointwise_cdf_spec
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (m σ : ℝ)
    (hσ : 0 < σ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hMean : ∫ ω, X 0 ω ∂μ = m)
    (hVariance : Var[X 0; μ] = σ ^ 2) :
    convergence_in_distribution_normalized_sum_pointwise_cdf
        μ X m σ hσ hX hIndep hIdent hMean hVariance ↔
      ∀ t : ℝ, Filter.Tendsto
        (fun N : ℕ ↦
          NumStability.HDP.Scalar.LimitTheorems.probabilityLaw
            (centered_normalized_partial_sum X m σ (N + 1))
            (zn_aemeasurable μ X m σ (N + 1)
              (fun i ↦ (hX i).aemeasurable))
            (Set.Iic t))
        Filter.atTop
        (nhds (standard_normal_probability (Set.Iic t))) :=
  Iff.rfl

end NumStability.HDP.Contract
