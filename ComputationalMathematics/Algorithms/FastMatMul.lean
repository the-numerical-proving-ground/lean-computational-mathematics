import ComputationalMathematics.Algorithms.FastMatMul.Internal.LegacyBounds
import ComputationalMathematics.Algorithms.FastMatMul.Recurrences
import ComputationalMathematics.Source.FastMatrixMultiplication

/-!
# Fast matrix multiplication

Historical complete-family entry point for fast matrix multiplication. It
exports the reusable recurrence API, the formalization, and the
unsupported legacy declarations that this path exposed before the semantic
split. New code should import a specific reusable module or the canonical
`ComputationalMathematics.Source.FastMatrixMultiplication` source entry point.
-/
