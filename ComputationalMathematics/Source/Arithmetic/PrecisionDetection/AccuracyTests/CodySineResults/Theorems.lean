import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ComputationalMathematics.Analysis.FloatingPointArithmetic.Format
import ComputationalMathematics.Analysis.FloatingPointArithmetic.NearestRoundingError
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Source.RoundingError.ElementaryFunctions.CompensatedLogarithm.Basic
import ComputationalMathematics.Source.RoundingError.Accumulation.Accumulation.Basic
import ComputationalMathematics.Source.Arithmetic.PrecisionDetection.AccuracyTests.Basic
import ComputationalMathematics.Analysis.Approximation.SineTaylor.OddDegreeFiveError.Theorems

/-!
# Sine approximation imports

Historical import path re-exporting the general sine Taylor approximation and its error bound.
-/
