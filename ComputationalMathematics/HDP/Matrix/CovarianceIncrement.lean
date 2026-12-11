import ComputationalMathematics.HDP.Matrix.CovarianceEstimation
import ComputationalMathematics.HDP.Matrix.BoundedSampleSecondMoment
import Mathlib.Tactic

/-!
# Bounds for centered rank-one sample increments

The population RMS assumption gives the exact coefficient-two increment bound,
with genuine finite moments and both trace/operator-norm comparisons. Full
vector-law equality transfers the bound without an independence assumption.
Zero dimension, empty sample families and singular populations are retained.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.CovarianceIncrement
open NumStability
open RankOneSamples RankOneMoments CenteredRankOneVariance RealSpectral

/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- The actual operator-norm triangle bound for a rank-one increment. -/
lemma operatorNorm_outer_sub_le {n : ℕ} (x : Vec n) (S : Mat n) :
    realMatrixOperatorNorm (outer x - S) ≤ ‖x‖ ^ 2 + realMatrixOperatorNorm S := by
  simpa only [norm_outer] using BoundedSampleSecondMoment.operatorNorm_sub_le (outer x) S

/-- Actual population moments and the full exact increment-bound chain. -/
@[nolint unusedArguments]
theorem population_increment_chain {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Vec n)
    (hX : Measurable X) (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) :
    Integrable (fun ω => outer (X ω)) P ∧
    RawPSD (meanOuter P X) ∧
    Matrix.trace (meanOuter P X) = (∫ ω, ‖X ω‖ ^ 2 ∂P) ∧
    realMatrixOperatorNorm (meanOuter P X) ≤ Matrix.trace (meanOuter P X) ∧
    Matrix.trace (meanOuter P X) ≤ (n : ℝ) * realMatrixOperatorNorm (meanOuter P X) ∧
    (K ^ 2 * Matrix.trace (meanOuter P X) + realMatrixOperatorNorm (meanOuter P X) ≤
      2 * K ^ 2 * Matrix.trace (meanOuter P X)) ∧
    (∀ᵐ ω ∂P,
      (realMatrixOperatorNorm (outer (X ω) - meanOuter P X) ≤
        ‖X ω‖ ^ 2 + realMatrixOperatorNorm (meanOuter P X)) ∧
      (‖X ω‖ ^ 2 + realMatrixOperatorNorm (meanOuter P X) ≤
        K ^ 2 * Matrix.trace (meanOuter P X) + realMatrixOperatorNorm (meanOuter P X)) ∧
      realMatrixOperatorNorm (outer (X ω) - meanOuter P X) ≤
        2 * K ^ 2 * Matrix.trace (meanOuter P X)) := by
  obtain ⟨hi, hp, ht, hl, hu⟩ := CovarianceEstimation.population_moment_data P X hX h2
  have hbsq := CovarianceEstimation.population_bound_to_trace_square P X hX h2 K hK hb
  have hr0 := BoundedSampleSecondMoment.operatorNorm_nonneg (meanOuter P X)
  have ht0 : 0 ≤ Matrix.trace (meanOuter P X) := hr0.trans hl
  have hKsq : 1 ≤ K ^ 2 := by nlinarith [sq_nonneg (K - 1)]
  have hKT : Matrix.trace (meanOuter P X) ≤ K ^ 2 * Matrix.trace (meanOuter P X) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hKsq ht0
  have hend : K ^ 2 * Matrix.trace (meanOuter P X) + realMatrixOperatorNorm (meanOuter P X) ≤
      2 * K ^ 2 * Matrix.trace (meanOuter P X) := by nlinarith
  refine ⟨hi, hp, ht, hl, hu, hend, ?_⟩
  filter_upwards [hbsq] with ω hω
  have hfirst := operatorNorm_outer_sub_le (X ω) (meanOuter P X)
  have hsecond : ‖X ω‖ ^ 2 + realMatrixOperatorNorm (meanOuter P X) ≤
      K ^ 2 * Matrix.trace (meanOuter P X) + realMatrixOperatorNorm (meanOuter P X) :=
    add_le_add hω le_rfl
  exact ⟨hfirst, hsecond, hfirst.trans (hsecond.trans hend)⟩

/-- Full-vector identical laws transfer the derived increment bound.
The moment/bound transfer needs no sample independence or positive sample size. -/
theorem sample_increment_bound {n m : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs)
    (X : Ω → Vec n) (Xi : Fin m → Ωs → Vec n)
    (hX : Measurable X) (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (hid : ∀ i, IdentDistrib (Xi i) X Q P) (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) :
    ∀ i, ∀ᵐ ω ∂Q, realMatrixOperatorNorm (outer (Xi i ω) - meanOuter P X) ≤
      2 * K ^ 2 * Matrix.trace (meanOuter P X) := by
  obtain ⟨_, _, _, _, _, hend, _⟩ := population_increment_chain P X hX h2 K hK hb
  obtain ⟨_, _, hsq⟩ := CovarianceEstimation.iid_outer_mean_and_bound P Q X Xi hX h2 hid K hK hb
  intro i
  filter_upwards [hsq i] with ω hω
  calc
    realMatrixOperatorNorm (outer (Xi i ω) - meanOuter P X) ≤
        ‖Xi i ω‖ ^ 2 + realMatrixOperatorNorm (meanOuter P X) :=
      operatorNorm_outer_sub_le _ _
    _ ≤ K ^ 2 * Matrix.trace (meanOuter P X) + realMatrixOperatorNorm (meanOuter P X) :=
      add_le_add hω le_rfl
    _ ≤ 2 * K ^ 2 * Matrix.trace (meanOuter P X) := hend

end NumStability.HDP.Matrix.CovarianceIncrement
