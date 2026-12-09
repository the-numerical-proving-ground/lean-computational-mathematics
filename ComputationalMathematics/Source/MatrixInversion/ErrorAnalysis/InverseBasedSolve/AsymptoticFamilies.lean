import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Algorithms.MatVec
import ComputationalMathematics.Algorithms.TestMatrices.UpperTriangularStress
import ComputationalMathematics.Analysis.Error.RoundingProducts.Core
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.HadamardDeterminant
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.MatrixInversion.ErrorAnalysis.Perturbation.InverseErrorAnalysis.AsymptoticFamilies
import ComputationalMathematics.Source.MatrixInversion.ErrorAnalysis.Perturbation.InverseErrorAnalysis.ForwardErrorEndpoint

/-!
# InverseBasedSolve AsymptoticFamilies

Canonical destination for material split out of
`NumStability.Algorithms.Ch14AsymptoticFamilies` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Filter Asymptotics
open scoped BigOperators Topology
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/-- The varying right-inverse remainder. -/
noncomputable def inverseBasedSolveRight_familyRemainder
    {ι : Type*} {l : Filter ι} (n : ℕ)
    (A A_inv : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (F : InverseBasedSolveRightFamily ι l n A) (i : Fin n) (t : ι) : ℝ :=
  (F.model t).u ^ 2 *
    (gammaQuadraticCoefficient (F.model t) (n + 1) *
        matMulVec n (absMatrix n A_inv)
          (matMulVec n (absMatrix n A)
            (matMulVec n (absMatrix n A_inv) (absVec n b))) i +
      matrixInverseGammaUnitCoefficient (F.model t) (n + 1) *
        matMulVec n (absMatrix n A_inv)
          (matMulVec n (absMatrix n A)
            (matMulVec n
              (matrixInverseRightResidualEnvelopeRemainder n A A_inv (F.inverse t))
              (absVec n b))) i)

noncomputable def inverseBasedSolveLeft_familyRemainder
    {ι : Type*} {l : Filter ι} (n : ℕ)
    (A A_inv : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (F : InverseBasedSolveLeftFamily ι l n A) (i : Fin n) (t : ι) : ℝ :=
  (F.model t).u ^ 2 *
    (gammaQuadraticCoefficient (F.model t) (n + 1) *
        matMulVec n (absMatrix n A_inv)
          (matMulVec n (absMatrix n A) (absVec n x)) i +
      matrixInverseGammaUnitCoefficient (F.model t) (n + 1) *
        matMulVec n
          (matrixInverseLeftResidualEnvelopeRemainder n A A_inv (F.inverse t))
          (matMulVec n (absMatrix n A) (absVec n x)) i)

end MatrixInverseAnalysis
end NumStability
