import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Block
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.MatVec
import ComputationalMathematics.Algorithms.MatrixPowers.ComputedIteration.Model
import ComputationalMathematics.Algorithms.PolynomialEvaluation.MatrixNorms
import ComputationalMathematics.Analysis.Conditioning.DistanceToSingularity
import ComputationalMathematics.Analysis.FunctionalCalculus.Resolvent.Analyticity
import ComputationalMathematics.Analysis.FunctionalCalculus.Resolvent.DunfordResidue
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.BaiDemmelGu.DistanceToInstability
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.BaiDemmelGu.StabilityRadius
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.ExactNormBounds.Complex
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.ExactNormBounds.Real
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.JordanScaling.Complex
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.JordanScaling.RealDiagonal
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.JordanScaling.RealJordan
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.Kreiss.ResolventBound
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.Spijker.PlanarAlgebra
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.Spijker.PlanarAnalysis
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.Spijker.PlanarArcLength.Variation
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.Spijker.ProjectionIntegral
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.Spijker.Rational
import ComputationalMathematics.Analysis.LinearOperators.Pseudospectra.Perturbation.ConvergenceCriterion
import ComputationalMathematics.Analysis.LinearOperators.Pseudospectra.Perturbation.Definitions
import ComputationalMathematics.Analysis.LinearOperators.Pseudospectra.PowerBounds.Contour
import ComputationalMathematics.Analysis.LinearOperators.Pseudospectra.Resolvent.LowerBounds
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.Basic
import ComputationalMathematics.Analysis.MatrixNorms.SpectralRadius
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Analysis.SingularValues.Basic
import ComputationalMathematics.Source.MatrixPowers.ExactBounds.MatrixPowerBounds.JordanBounds.RealDiagonal
import ComputationalMathematics.Source.MatrixPowers.ExactBounds.MatrixPowerBounds.JordanBounds.RealJordan
import ComputationalMathematics.Source.MatrixPowers.ExactBounds.MatrixPowerBounds.NamedBounds.BaiDemmelGu
import ComputationalMathematics.Source.MatrixPowers.ExactBounds.MatrixPowerBounds.NamedBounds.Kreiss
import ComputationalMathematics.Source.MatrixPowers.ExactBounds.MatrixPowerBounds.NamedBounds.SpijkerKreiss
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.ResolventPowerBounds.ComplexSimilarity
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.ResolventPowerBounds.ComputedIteration
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.ResolventPowerBounds.PowerBound
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.MatrixPowerConvergence.ComplexJordan
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.MatrixPowerConvergence.PseudospectralCriterion
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.MatrixPowerConvergence.PseudospectralPackaging
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.MatrixPowerConvergence.RealCases
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.MatrixPowerConvergence.RealJordan

/-!
# Bounds

R07 canonical `source` leaf. Exact unconditional Kreiss correspondence aliases (`NumStability.kreiss_two_sided_proved`, `NumStability.kreiss_upper_proved`); the dedicated source-strength family keeps them separate from the reusable finite-dimensional bounds.

Whole declaration commands are copied byte-for-byte from `NumStability.Analysis.MatrixPowersSpijkerClosure`. Declaration names, visibility, namespaces, signatures, and proofs are unchanged; authored-private names are re-mangled only by their reviewed destination module.
-/


namespace NumStability

open scoped Real Topology ComplexOrder
open Complex Metric Set MeasureTheory

noncomputable section

/-- Unconditional literal upper endpoint in the notation. -/
theorem kreiss_upper_proved
    {n : ℕ} [Nonempty (Fin n)]
    (A : CStarMatrix (Fin n) (Fin n) ℂ)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A)
    (hbdd : BddAbove (kreissResolventValueSet A)) :
    matrixPowerNormSup A ≤
      Real.exp 1 * n * kreissConstant A :=
  kreiss_upper_of_spijker
    (spijkerArcLengthBound_proved n) A hres hbdd

/-- Unconditional two-sided finite-dimensional Kreiss theorem, closing the
 Spijker dependency. -/
theorem kreiss_two_sided_proved
    {n : ℕ} [Nonempty (Fin n)]
    (A : CStarMatrix (Fin n) (Fin n) ℂ)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A)
    (hbdd : BddAbove (kreissResolventValueSet A)) :
    kreissConstant A ≤ matrixPowerNormSup A ∧
      matrixPowerNormSup A ≤ Real.exp 1 * n * kreissConstant A :=
  kreiss_two_sided_of_spijker
    (spijkerArcLengthBound_proved n) A hres hbdd

end
end NumStability
