import ComputationalMathematics.Source.RoundingError.Summation.AlternativeCompensation
import ComputationalMathematics.Source.RoundingError.Summation.CompensatedForwardError
import ComputationalMathematics.Source.RoundingError.Summation.CompensatedInitialization
import ComputationalMathematics.Source.RoundingError.Summation.CompensatedReturnedSum
import ComputationalMathematics.Source.RoundingError.Summation.CorrectionExactness
import ComputationalMathematics.Source.RoundingError.Summation.FiniteCompensation.FiniteFormat
import ComputationalMathematics.Source.RoundingError.Summation.FiniteCompensation.NoGuardKahanCounterexample

/-!
# Finite Compensation

Canonical declaration-free entry point for the algorithm, equations
, and the ordinary-Kahan no-guard warning. Finite-format
realizations are provided by the dedicated section surface.
-/
