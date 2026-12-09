-- ComputationalMathematics/Source/StatisticalComputation/Variance/SampleVariance/IeeeSingleOnePassCounterexample/Results.lean
--
-- Canonical destination introduced by reorganization wave R03
-- (phase branch B0005, projection P0005).
--
-- Split component of a mixed/multi-destination owner.
-- Historical owner: `NumStability.Analysis.SampleVariance`. Public names, namespaces, kinds, visibility,
-- types, attributes and proofs are preserved exactly; private names carry
-- only the approved P0005 module-prefix normalization.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Basic
import ComputationalMathematics.Analysis.Error.Measures.ScalarDefinitions
import ComputationalMathematics.Analysis.FloatingPointArithmetic.IeeeSpecialValueOperations.Results
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Statistics.SampleVariance.Core
import ComputationalMathematics.Analysis.Statistics.SampleVariance.TwoPass
import ComputationalMathematics.Analysis.Statistics.SampleVariance.Updating
import ComputationalMathematics.Analysis.Summation.ErrorBounds
import ComputationalMathematics.Source.StatisticalComputation.Variance.Conditioning.SampleVarianceConditioning.ConditionNumbers
import ComputationalMathematics.Source.StatisticalComputation.Variance.TwoPassSampleVariance.Bounds
import ComputationalMathematics.Source.StatisticalComputation.Variance.SampleVariance.Examples

/-!
# Results

Relocated from `NumStability.Analysis.SampleVariance` by wave R03 under the frozen B0005 declaration
route and the P0005 baseline projection.
-/


-- Analysis/SampleVariance.lean
--
-- Exact sample-variance algebra for,.
















namespace NumStability

open scoped BigOperators Topology

/-!
# Sample-Variance Algebra


diagnostic proved here.
-/

private abbrev sampleVarianceIeeeSingleFormat : FloatingPointFormat :=
  FloatingPointFormat.ieeeSingleFormat


private theorem ieeeSingleFiniteSystem_of_normalizedExponentRepresentation
    {x : ℝ} {e : ℤ}
    (h : sampleVarianceIeeeSingleFormat.normalizedExponentRepresentation x e) :
    sampleVarianceIeeeSingleFormat.finiteSystem x :=
  Or.inr (Or.inl
    (FloatingPointFormat.normalizedExponentRepresentation_normalizedSystem h))

private theorem ieeeSingle_finiteSystem_300060000 :
    sampleVarianceIeeeSingleFormat.finiteSystem (300060000 : ℝ) := by
  apply ieeeSingleFiniteSystem_of_normalizedExponentRepresentation (e := 29)
  refine ⟨false, 9376875, ?_, ?_, ?_⟩
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa, FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.exponentInRange]
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedValue, FloatingPointFormat.signValue,
      FloatingPointFormat.betaR]
    try rfl


private theorem ieeeSingle_finiteSystem_300059968 :
    sampleVarianceIeeeSingleFormat.finiteSystem (300059968 : ℝ) := by
  apply ieeeSingleFiniteSystem_of_normalizedExponentRepresentation (e := 29)
  refine ⟨false, 9376874, ?_, ?_, ?_⟩
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa, FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.exponentInRange]
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedValue, FloatingPointFormat.signValue,
      FloatingPointFormat.betaR]
    try rfl


private theorem ieeeSingle_finiteSystem_neg32 :
    sampleVarianceIeeeSingleFormat.finiteSystem (-32 : ℝ) := by
  apply ieeeSingleFiniteSystem_of_normalizedExponentRepresentation (e := 6)
  refine ⟨true, 8388608, ?_, ?_, ?_⟩
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa, FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.exponentInRange]
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedValue, FloatingPointFormat.signValue,
      FloatingPointFormat.betaR]
    try rfl


private theorem ieeeSingle_finiteSystem_neg16 :
    sampleVarianceIeeeSingleFormat.finiteSystem (-16 : ℝ) := by
  apply ieeeSingleFiniteSystem_of_normalizedExponentRepresentation (e := 5)
  refine ⟨true, 8388608, ?_, ?_, ?_⟩
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa, FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.exponentInRange]
  · norm_num [sampleVarianceIeeeSingleFormat, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedValue, FloatingPointFormat.signValue,
      FloatingPointFormat.betaR]
    try rfl

/-- Rounded binary32 final numerator from the supplied negative aggregate
diagnostic. -/
noncomputable def sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator :
    ℝ :=
  FloatingPointFormat.finiteRoundToEvenOp sampleVarianceIeeeSingleFormat
    BasicOp.sub sampleVarianceOnePassIeeeSingleNegativeAggregate_sumSq
    sampleVarianceOnePassIeeeSingleNegativeAggregate_meanSquareTerm


/-- Rounded binary32 final variance quotient from the supplied negative
aggregate diagnostic. -/
noncomputable def sampleVarianceOnePassIeeeSingleNegativeAggregateTrace : ℝ :=
  FloatingPointFormat.finiteRoundToEvenOp sampleVarianceIeeeSingleFormat
    BasicOp.div sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator 2


/-- The supplied rounded aggregates are binary32 finite-system values. -/
theorem sampleVarianceOnePassIeeeSingleNegativeAggregate_inputs_finiteSystem :
    sampleVarianceIeeeSingleFormat.finiteSystem
        sampleVarianceOnePassIeeeSingleNegativeAggregate_sumSq ∧
      sampleVarianceIeeeSingleFormat.finiteSystem
        sampleVarianceOnePassIeeeSingleNegativeAggregate_meanSquareTerm := by
  exact ⟨by
      simpa [sampleVarianceOnePassIeeeSingleNegativeAggregate_sumSq] using
        ieeeSingle_finiteSystem_300059968,
    by
      simpa [sampleVarianceOnePassIeeeSingleNegativeAggregate_meanSquareTerm] using
        ieeeSingle_finiteSystem_300060000⟩


/-- The final rounded subtraction in the supplied negative aggregate diagnostic
is exact and gives `-32`. -/
theorem sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator_eq :
    sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator = -32 := by
  have hfinite :
      sampleVarianceIeeeSingleFormat.finiteSystem
        (BasicOp.exact BasicOp.sub
          sampleVarianceOnePassIeeeSingleNegativeAggregate_sumSq
          sampleVarianceOnePassIeeeSingleNegativeAggregate_meanSquareTerm) := by
    have hcalc :
        BasicOp.exact BasicOp.sub
            sampleVarianceOnePassIeeeSingleNegativeAggregate_sumSq
            sampleVarianceOnePassIeeeSingleNegativeAggregate_meanSquareTerm =
          (-32 : ℝ) := by
      norm_num [BasicOp.exact, sampleVarianceOnePassIeeeSingleNegativeAggregate_sumSq,
        sampleVarianceOnePassIeeeSingleNegativeAggregate_meanSquareTerm]
    simpa [hcalc] using ieeeSingle_finiteSystem_neg32
  unfold sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator
  rw [FloatingPointFormat.finiteRoundToEvenOp_eq_exact_of_finiteSystem hfinite]
  norm_num [BasicOp.exact, sampleVarianceOnePassIeeeSingleNegativeAggregate_sumSq,
    sampleVarianceOnePassIeeeSingleNegativeAggregate_meanSquareTerm]


/-- The supplied rounded-aggregate final operation trace returns the concrete
negative binary32 value `-16`. -/
theorem sampleVarianceOnePassIeeeSingleNegativeAggregateTrace_eq_neg_sixteen :
    sampleVarianceOnePassIeeeSingleNegativeAggregateTrace = -16 := by
  have hfinite :
      sampleVarianceIeeeSingleFormat.finiteSystem
        (BasicOp.exact BasicOp.div
          sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator 2) := by
    have hcalc :
        BasicOp.exact BasicOp.div
            sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator 2 =
          (-16 : ℝ) := by
      rw [sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator_eq]
      norm_num [BasicOp.exact]
    simpa [hcalc] using ieeeSingle_finiteSystem_neg16
  unfold sampleVarianceOnePassIeeeSingleNegativeAggregateTrace
  rw [FloatingPointFormat.finiteRoundToEvenOp_eq_exact_of_finiteSystem hfinite,
    sampleVarianceOnePassIeeeSingleNegativeAggregate_numerator_eq]
  norm_num [BasicOp.exact]


/-- The supplied rounded-aggregate final operation trace is strictly negative. -/
theorem sampleVarianceOnePassIeeeSingleNegativeAggregateTrace_lt_zero :
    sampleVarianceOnePassIeeeSingleNegativeAggregateTrace < 0 := by
  rw [sampleVarianceOnePassIeeeSingleNegativeAggregateTrace_eq_neg_sixteen]
  norm_num

end NumStability
