import ComputationalMathematics.FloatingPoint.IEEE.NaiveMaximum
import ComputationalMathematics.Source.RoundingError.ElementaryFunctions.StableTriangleArea

/-!
# Naive Maximum

Canonical source locator for the naive maximum branch with IEEE NaN operands.
The reusable implementation lives in
`NumStability.FloatingPoint.IEEE.NaiveMaximum`.

This module also temporarily re-exports the Heron surface. That
surface was published from this path before the repository's historical
one-place numbering offset was corrected. New code should import
`ComputationalMathematics.Source.RoundingError.ElementaryFunctions.StableTriangleArea` for those theorems.
-/
