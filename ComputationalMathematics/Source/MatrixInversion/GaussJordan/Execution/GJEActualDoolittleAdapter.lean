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
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.DoolittleResiduals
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
import ComputationalMathematics.Source.MatrixInversion.Determinants.PerturbationBounds

/-!
# Execution GJEActualDoolittleAdapter

Canonical destination for material split out of
`NumStability.Algorithms.Ch14GJEActualDoolittleAdapter` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Filter Asymptotics
open scoped BigOperators Topology
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/-- The computed lower factor produced by the literal square
loop used as phase one of. -/
noncomputable def gjeActualDoolittleL {n : Nat}
    (fp : FPModel) (A : Fin n -> Fin n -> Real) :
    Fin n -> Fin n -> Real :=
  rectRoundedLoopL fp (Nat.le_refl n) A

/-- The computed upper factor produced by the literal square
loop used as phase one of. -/
noncomputable def gjeActualDoolittleU {n : Nat}
    (fp : FPModel) (A : Fin n -> Fin n -> Real) :
    Fin n -> Fin n -> Real :=
  rectRoundedLoopU fp (Nat.le_refl n) A

/-- The actual state handed from rounded Doolittle elimination and rounded
forward substitution to 's second phase. -/
noncomputable def gjeActualDoolittleInitial {n : Nat}
    (fp : FPModel) (A : Fin n -> Fin n -> Real) (b : Fin n -> Real) :
    GJEState n where
  matrix := gjeActualDoolittleU fp A
  rhs := fl_forwardSub fp n (gjeActualDoolittleL fp A) b

@[simp] theorem gjeActualDoolittleInitial_matrix {n : Nat}
    (fp : FPModel) (A : Fin n -> Fin n -> Real) (b : Fin n -> Real) :
    (gjeActualDoolittleInitial fp A b).matrix =
      gjeActualDoolittleU fp A := by
  rfl

@[simp] theorem gjeActualDoolittleInitial_rhs {n : Nat}
    (fp : FPModel) (A : Fin n -> Fin n -> Real) (b : Fin n -> Real) :
    (gjeActualDoolittleInitial fp A b).rhs =
      fl_forwardSub fp n (gjeActualDoolittleL fp A) b := by
  rfl

/-- Constructor for an operational family whose first stage
is not an abstract LU certificate: `L_hat`, `U_hat`, and the forward RHS are
definitionally the literal rounded Doolittle/forward-substitution executors,
and `lu_certificate` is proved by the executable endpoint.

The remaining hypotheses are successful-run conditions (nonzero pivots and
inverse/solve witnesses) plus local boundedness used by the family-level
Landau statements.  None is a residual or forward-error conclusion. -/
noncomputable def gjeFinalizedFamily_of_actualDoolittle
    {I : Type*} {l : Filter I} {n : Nat}
    (model : I -> FPModel) (A : Fin n -> Fin n -> Real)
    (b : Fin n -> Real)
    (U_inv : I -> Fin n -> Fin n -> Real)
    (z : I -> Fin n -> Real)
    (hunit : Tendsto (fun t => (model t).u) l (nhds 0))
    (hvalid_n : forall t, gammaValid (model t) n)
    (hvalid_one : forall t, gammaValid (model t) 1)
    (hvalid_three : forall t, gammaValid (model t) 3)
    (hn : 1 <= n)
    (hUdiag : forall t k, gjeActualDoolittleU (model t) A k k ≠ 0)
    (hpivots : forall t q, (hq : q < n - 1) ->
      gjeFinalizedSourceTraceMatrix (model t) 1
        (gjeActualDoolittleInitial (model t) A b) (1 + q)
        ⟨1 + q, by omega⟩ ⟨1 + q, by omega⟩ ≠ 0)
    (hinverse : forall t, IsInverse n
      (gjeActualDoolittleU (model t) A) (U_inv t))
    (hsolve : forall t i,
      matMulVec n (gjeActualDoolittleU (model t) A) (z t) i =
        fl_forwardSub (model t) n
          (gjeActualDoolittleL (model t) A) b i)
    (hLone : MatrixFamilyIsBigOOne l
      (fun t => gjeActualDoolittleL (model t) A))
    (hUone : MatrixFamilyIsBigOOne l
      (fun t => gjeActualDoolittleU (model t) A))
    (hXone : MatrixFamilyIsBigOOne l (fun t =>
      gjeFinalizedSourceXabs (model t)
        (gjeActualDoolittleInitial (model t) A b)))
    (hPone : MatrixFamilyIsBigOOne l (fun t =>
      gjeNormalizedPabs n
        (gjeBeforeFinalDivision (model t)
          (gjeActualDoolittleInitial (model t) A b)).matrix
        (gjeFinalizedSourcePabs (model t)
          (gjeActualDoolittleInitial (model t) A b))))
    (hyone : VectorFamilyIsBigOOne l (fun t =>
      fl_forwardSub (model t) n
        (gjeActualDoolittleL (model t) A) b))
    (houtone : VectorFamilyIsBigOOne l (fun t =>
      gjeFinalizedDivOutput (model t)
        (gjeActualDoolittleInitial (model t) A b)))
    (hUinvone : MatrixFamilyIsBigOOne l U_inv)
    (hzone : VectorFamilyIsBigOOne l z) :
    GJEFinalizedFamily I l n A b where
  model := model
  L_hat := fun t => gjeActualDoolittleL (model t) A
  initial := fun t => gjeActualDoolittleInitial (model t) A b
  U_inv := U_inv
  z := z
  unit_tendsto_zero := hunit
  lu_certificate := fun t => by
    simpa [gjeActualDoolittleL, gjeActualDoolittleU,
      gjeActualDoolittleInitial] using
      rectRoundedLoop_square_to_LUBackwardError_source
        (model t) A (by
          simpa [gjeActualDoolittleU] using hUdiag t) (hvalid_n t)
  valid_n := hvalid_n
  valid_one := hvalid_one
  valid_three := hvalid_three
  dimension_pos := hn
  diagonal_nonzero := hUdiag
  forward_start := fun _ => rfl
  pivots_nonzero := hpivots
  computed_upper_inverse := hinverse
  upper_solve := hsolve
  L_hat_isBigO_one := hLone
  U_hat_isBigO_one := hUone
  source_Xabs_isBigO_one := hXone
  normalized_Pabs_isBigO_one := hPone
  y_isBigO_one := hyone
  output_isBigO_one := houtone
  U_inv_isBigO_one := hUinvone
  z_isBigO_one := hzone

end MatrixInverseAnalysis
end NumStability
