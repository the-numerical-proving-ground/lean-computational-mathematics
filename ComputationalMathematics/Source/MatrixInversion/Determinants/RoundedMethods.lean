import ComputationalMathematics.Algorithms.DotProduct
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.MatrixInversion.Determinants.RoundedMethods.FloatingPointDeterminant.HymanBackwardError
import ComputationalMathematics.Source.MatrixInversion.Determinants.RoundedMethods.HymanDeterminant.MatrixInversion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounded Methods

Declaration-free source aggregate. Every declaration moved unchanged to
`ComputationalMathematics.Source.MatrixInversion.Determinants.RoundedMethods.FloatingPointDeterminant.HymanBackwardError` during wave R08; this module imports the canonical children so
existing imports of this path keep resolving and the family contract is
advertised from one place.
-/
