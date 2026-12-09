import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.Logic.Equiv.Basic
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
import ComputationalMathematics.Analysis.FirstOrder.MatrixFamilies.AsymptoticFamilies
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseAbsolute.Basic
import ComputationalMathematics.Analysis.MatrixNorms.HadamardDeterminant
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsPrelude
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.BackwardError
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance
import ComputationalMathematics.Source.LUFactorization.Structured.TridiagonalAndNonnegative
import ComputationalMathematics.Source.LUFactorization.Pivoting.DiagonalScaling
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.StageEntryBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.ResolventBounds
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.AbsoluteFactorBounds.AbsoluteFactorNorm.Endpoints
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Execution.GJEFinalDivisionClosure
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Execution.GJEOperationalBridge
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Pivoting.GaussJordanPivoting
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanQConstruction
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.DiagonalDominance.DiagonalDominance.WeakFamily
import ComputationalMathematics.Source.MatrixInversion.Determinants.PerturbationBounds

/-!
# DiagonalDominance FinalDivisionFamilyClosure

Canonical destination for material split out of
`NumStability.Algorithms.Ch14GJERowDominantFinalDivisionFamilyClosure` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Filter Asymptotics
open scoped BigOperators Topology
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/-- Successful weakly row-diagonally-dominant runs of the literal final-
division executor along a vanishing-roundoff family.

The extra fields are source structure: a fixed exact no-pivot factorization
`A = L*U`, its fixed exact upper inverse, a fixed source inverse, and a fixed
exact solution.  The computed factors are related to `A` only by the
operation-derived `LUBackwardError` in `gje`; in particular, this contract
does not force the first-stage factorization error to vanish.  No residual,
forward-error, proximity, or remainder conclusion is stored in the contract. -/
structure GJERowDominantFinalizedRunFamily
    (I : Type*) (l : Filter I) (n : Nat)
    (A A_inv : Fin n -> Fin n -> Real)
    (b x : Fin n -> Real) where
  gje : GJEFinalizedFamily I l n A b
  row_diag_dominant : IsRowDiagDominant n A
  determinant_ne_zero :
    Matrix.det (Matrix.of A : Matrix (Fin n) (Fin n) Real) ≠ 0
  L : Fin n -> Fin n -> Real
  U : Fin n -> Fin n -> Real
  U_inv : Fin n -> Fin n -> Real
  exact_lu : LUFactSpec n A L U
  exact_upper_inverse : IsInverse n U U_inv
  source_inverse : IsInverse n A A_inv
  exact_solution : forall i, matMulVec n A x i = b i
  exact_solution_nonzero : 0 < infNormVec x

/-- The computed inverse product. -/
noncomputable def gjeRowDominantFinalizedPrintedX
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) (t : I) :
    Fin n -> Fin n -> Real :=
  matMul n (absMatrix n (F.gje.initial t).matrix)
    (absMatrix n (F.gje.U_inv t))

/-- The absolute computed-versus-exact leading-object correction. -/
noncomputable def gjeRowDominantFinalizedResidualLeadingCorrection
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) (i : Fin n) : Real :=
  |gjeResidualS2 n (F.gje.L_hat t)
      (gjeRowDominantFinalizedPrintedX F t) (F.gje.initial t).matrix
      (gjeFinalizedFamilyOutput F.gje t) i -
    gjeResidualS2 n F.L
      (gjeRowDominantWeakExactX n F.U F.U_inv) F.U
      (gjeFinalizedFamilyOutput F.gje t) i|

/-- The actual named terminal term from the relation, evaluated at the literal
`fl_div` output. -/
noncomputable def gjeRowDominantFinalizedResidualTerminal
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) (i : Fin n) : Real :=
  gjeResidualFinalizedPrintedHigherOrder (F.gje.model t)
    (F.gje.L_hat t) (F.gje.initial t).matrix (F.gje.U_inv t)
    (gjeFinalizedFamilyXabs F.gje t)
    (gjeFinalizedFamilyNormalizedPabs F.gje t)
    (F.gje.initial t).rhs (gjeFinalizedFamilyOutput F.gje t) i

/-- Full residual remainder. It contains the actual
terminal plus the explicit `u * O(u)` transfer from computed factors to the
fixed exact row-dominant factors. -/
noncomputable def gjeRowDominantFinalizedResidualRemainder
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) (i : Fin n) : Real :=
  8 * (n : Real) * (F.gje.model t).u *
      gjeRowDominantFinalizedResidualLeadingCorrection F t i +
    gjeRowDominantFinalizedResidualTerminal F t i

/-- The actual terminal vector from the relation, evaluated at the literal
`fl_div` output. -/
noncomputable def gjeRowDominantFinalizedForwardTerminalVector
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) (i : Fin n) : Real :=
  gjeForwardFinalDivisionHigherOrder n (F.gje.model t) A_inv
    (F.gje.L_hat t) (F.gje.initial t).matrix
    (gjeFinalizedFamilyNormalizedPabs F.gje t)
    (F.gje.U_inv t) (F.gje.z t) (F.gje.initial t).rhs
    (gjeFinalizedFamilyOutput F.gje t) i

/-- Relative infinity norm of the actual terminal vector. -/
noncomputable def gjeRowDominantFinalizedForwardRelativeTerminal
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) : Real :=
  infNormVec (gjeRowDominantFinalizedForwardTerminalVector F t) /
    infNormVec x

/-- Full vector remainder after replacing the computed first-order
objects by the fixed exact LU objects.  The first summand is `u * O(u)` and
the second is the actual final-division terminal. -/
noncomputable def gjeRowDominantFinalizedForwardVectorRemainder
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) (i : Fin n) : Real :=
  2 * (n : Real) * (F.gje.model t).u *
      ((gjeForwardT1 n A_inv (F.gje.L_hat t)
          (F.gje.initial t).matrix
          (gjeFinalizedFamilyOutput F.gje t) i +
        3 * gjeForwardT2 n (absMatrix n (F.gje.U_inv t))
          (F.gje.initial t).matrix
          (gjeFinalizedFamilyOutput F.gje t) i) -
       (gjeForwardT1 n A_inv F.L F.U
          (gjeFinalizedFamilyOutput F.gje t) i +
        3 * gjeForwardT2 n (absMatrix n F.U_inv) F.U
          (gjeFinalizedFamilyOutput F.gje t) i)) +
    gjeRowDominantFinalizedForwardTerminalVector F t i

/-- Relative infinity norm of the full computed-to-exact forward remainder. -/
noncomputable def gjeRowDominantFinalizedForwardRelativeRemainder
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) : Real :=
  infNormVec (gjeRowDominantFinalizedForwardVectorRemainder F t) /
    infNormVec x

/-- first-order relative forward coefficient in. -/
noncomputable def gjeRowDominantFinalizedForwardLeadingCoefficient
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) : Real :=
  4 * (n : Real) ^ 3 * (F.gje.model t).u *
    (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
      A A_inv + 3)

theorem gjeRowDominantFinalizedForwardLeadingCoefficient_tendsto_zero
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    Tendsto (gjeRowDominantFinalizedForwardLeadingCoefficient F) l
      (nhds 0) := by
  let K : Real := 4 * (n : Real) ^ 3 *
    (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
      A A_inv + 3)
  have h := F.gje.unit_tendsto_zero.const_mul K
  convert h using 1
  · funext t
    dsimp [gjeRowDominantFinalizedForwardLeadingCoefficient, K]
    ring
  · simp

theorem gjeRowDominantFinalizedForwardLeadingCoefficient_nonneg
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) (t : I) :
    0 <= gjeRowDominantFinalizedForwardLeadingCoefficient F t := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos
  have hk := kappaInf_nonneg n hn A A_inv
  have hu := (F.gje.model t).u_nonneg
  unfold gjeRowDominantFinalizedForwardLeadingCoefficient
  positivity

/-- Exact correction after eliminating the computed/exact norm ratio from
the actual-output forward bound.  If `C` is the printed coefficient and `rho`
the full relative computed-to-exact remainder, this is
`C^2/(1-C)+rho/(1-C)`. -/
noncomputable def gjeRowDominantFinalizedForwardPrintedRemainder
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I) : Real :=
  let C := gjeRowDominantFinalizedForwardLeadingCoefficient F t
  C ^ 2 / (1 - C) +
    gjeRowDominantFinalizedForwardRelativeRemainder F t / (1 - C)

end MatrixInverseAnalysis
end NumStability
