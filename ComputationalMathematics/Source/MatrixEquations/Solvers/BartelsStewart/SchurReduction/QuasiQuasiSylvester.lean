import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Equation.Rectangular
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Equation.Vectorization
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Solvers.QuasiTriangularBartelsStewart.QuasiQuasiSolve
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Solvers.QuasiTriangularBartelsStewart.QuasiTriangularSolve
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Solvers.QuasiTriangularBartelsStewart.SmallSystemRounding
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model

/-!
# Quasi Quasi Sylvester

W06 semantic leaf. Whole declaration commands are copied from the frozen C0005 owners; local private notations are expanded at their use sites.
-/

--
--
--
-- fully quasi-triangular
-- (real Schur) variant, Sylvester level.  Companion endpoint file to
-- the related development: the engine file proved the parametric rounded
-- Gaussian-elimination kernel (`flGESolve` with its
-- backward error), the rounded block back substitution over an interval
-- block partition (`flPartitionBackSub` with its -style block
-- backward error), and the quasi-quasi structural layer: the interleaved
-- two-column Bartels-Stewart ranking `sylvesterQQIndexEquiv`, under which
-- the coefficient `P = I_n kron R - S^T kron I_m` of a
-- quasi-triangular pair (`R` with 2 x 2 diagonal ROW blocks marked by
-- `dblR`, `S` with 2 x 2 diagonal COLUMN blocks marked by `dblS`) is block
-- upper triangular for the induced 1/2/4 interval partition
-- (`sylvesterQQBs`/`sylvesterQQBe`, `sylvesterQQPartition_valid`,
-- `sylvesterQQBackSubCoeff_zero`), with diagonal blocks identified in
-- factor entries by `sylvesterQQBlockCoeff_entry`.  This file instantiates
-- that engine on the Sylvester data and delivers the printed
-- the relevant relations-shaped statements for the fully quasi-quasi
-- Bartels-Stewart solve:
--
--  (P + DeltaP) vec(Z^) = vec(C~), with
--           |DeltaP| <= (1+rho) gamma_{nm+20} |P| componentwise under the
--           per-block growth certificates, and unconditionally with the
--           explicit |L^||U^|-shaped per-block elimination
--           budget (`sylvesterQQBudget`);
--  |vec(C~) - P vec(Z^)| <= (1+rho) gamma_{nm+20} (|P| |vec(Z^)|)
--           componentwise, and in the printed matrix shape
--           |C~ - R Z^ + Z^ S| <= (1+rho) gamma_{nm+20} (|R||Z^| + |Z^||S|)
--           entrywise,
--
-- for `Z^ = flSylvesterQQBlockBackSubSolve`, the computed quasi-quasi block
-- Bartels-Stewart solution of the substitution (defined here from
-- the engine's `flPartitionBackSub` on the interleaved reordered system).
--
-- Honest scope (inherited from the engine file):
-- * Schur factors are SUPPLIED (quasi-upper-triangular `R` with adjacent
--   2 x 2 diagonal row blocks marked by `dblR`, quasi-upper-triangular `S`
--   with adjacent 2 x 2 diagonal column blocks marked by `dblS`), as in the
--   printed setting; errors in computing the real Schur decompositions or
--   the transformed right-hand side belong to the relation and are not modeled
--   here.  `C~` is an arbitrary supplied right-hand side.
-- * The diagonal blocks of order 1, 2, 4 are solved by GE WITHOUT pivoting
--   (`flGESolve`).  The hypotheses are the honest per-block completion
--   certificates the engine takes: every COMPUTED pivot of every diagonal
--   block elimination is nonzero (`flGEPivots` on the explicit factor-entry
--   blocks `sylvesterQQDiagBlock`, which are exactly the shifted systems of
--   order <= 4 the printed algorithm solves on ). Nothing is
--   smuggled.
-- * GE is not componentwise backward stable relative to `|P|` alone: the
--   unconditional bound carries the explicit transported
--   `|L^||U^|`-shaped budget `sylvesterQQBudget` (the engine
--   `partitionBudget`: `flGEBudget` on the diagonal blocks, `|P|` off the
--   blocks; it dominates `|P|` entrywise).  The printed fully componentwise
--   shape takes the standard per-block budget-domination certificates
--   `flGEBudget <= (1 + rho) |block|` as an explicit hypothesis and carries
--   the explicit `(1+rho)` growth factor.
-- * The printed unspecified constant `c_{m,n} u` is realized as the honest
--   same-gamma-class envelope `gamma_{nm+20}`, the engine envelope
--   `gamma_{N + 5B}` at `N = nm`, `B = 4`: fold accumulation on
--   at most `nm` terms composed with the size-<=-4 kernel envelope
--   `gamma_{5*4} = gamma_20`.  We do not claim the printed letter constant.



namespace NumStability

namespace Wave16

open scoped BigOperators
open Wave15

-- ============================================================
-- The explicit factor-entry diagonal blocks of the substitution
-- ============================================================

































































-- ============================================================
-- The computed quasi-quasi Bartels-Stewart solution
-- ============================================================











































-- ============================================================
-- The transported per-entry elimination budget
-- ============================================================






















































































-- ============================================================
-- Transport of the engine hypotheses to the factor-entry blocks
-- ============================================================








































































-- ============================================================
--: rounded block-substitution backward error
-- ============================================================












































































































































-- ============================================================
--: componentwise residual consequence
-- ============================================================





























































































































































































































































































































































































































-- ============================================================
-- Source-numbered aliases
-- ============================================================

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for the
    explicit factor-entry diagonal-block identification of the interleaved
    reordered coefficient. -/
alias quasiquasi_sylvesterQQBlockSubCoeff_eq_diagBlock :=
  sylvesterQQBlockSubCoeff_eq_diagBlock

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for the
    vectorized/matrix bookkeeping of the computed rounded quasi-quasi
    Schur solve. -/
alias quasiquasi_vec_flSylvesterQQBlockBackSubSolve :=
  vec_flSylvesterQQBlockBackSubSolve

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for
    transport of the per-block computed-pivot completion certificates to
    the interleaved reordered system. -/
alias quasiquasi_sylvesterQQBlockPivots_transport :=
  sylvesterQQBlockPivots_transport

/-- with
    growth control, fully quasi-triangular (real Schur) variant:
    source-numbered alias for transport of the per-block budget-domination
    certificates that collapse the explicit GE fill-in into the
    componentwise `(1 + rho)` budget. -/
alias quasiquasi_sylvesterQQPartitionBudget_le_of_growth :=
  sylvesterQQPartitionBudget_le_of_growth

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for the
    unconditional backward-error model with the explicit transported
     elimination budget. -/
alias quasiquasi_sylvesterVecCoeff_blockBackSub_backward_error :=
  sylvesterVecCoeff_quasiQuasi_blockBackSub_backward_error

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for the
    printed fully componentwise backward-error model
    `(P + DeltaP) x^ = vec(C~)`, `|DeltaP| <= (1+rho) gamma_{nm+20} |P|`
    under the per-block pivot/growth certificates. -/
alias quasiquasi_sylvesterVecCoeff_blockBackSub_backward_error_componentwise :=
  sylvesterVecCoeff_quasiQuasi_blockBackSub_backward_error_componentwise

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for the
    vectorized componentwise residual consequence with the explicit
    transported elimination budget from the unconditional model. -/
alias quasiquasi_sylvesterVecCoeff_blockBackSub_componentwise_residual_with_budget :=
  sylvesterVecCoeff_quasiQuasi_blockBackSub_componentwise_residual_with_budget

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for the
    printed matrix residual consequence with the explicit GE fill-in
    excess from the unconditional model. -/
alias quasiquasi_sylvesterResidualRect_blockBackSub_componentwise_le_with_budget :=
  sylvesterResidualRect_quasiQuasi_blockBackSub_componentwise_le_with_budget

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for the
    vectorized componentwise residual consequence
    `|vec(C~) - P x^| <= (1+rho) gamma_{nm+20} (|P| |x^|)`. -/
alias quasiquasi_sylvesterVecCoeff_blockBackSub_componentwise_residual :=
  sylvesterVecCoeff_quasiQuasi_blockBackSub_componentwise_residual

/-- fully
    quasi-triangular (real Schur) variant: source-numbered alias for the
    printed matrix form
    `|C~ - R Z^ + Z^ S| <= (1+rho) gamma_{nm+20} (|R||Z^| + |Z^||S|)`. -/
alias quasiquasi_sylvesterResidualRect_blockBackSub_componentwise_le :=
  sylvesterResidualRect_quasiQuasi_blockBackSub_componentwise_le

/--
    fully quasi-triangular (real Schur) variant: source-numbered alias for
    the bundled componentwise backward-error and residual endpoint
    package. -/
alias quasiquasi_sylvesterVecCoeff_blockBackSub_componentwise_error_and_residual :=
  sylvesterVecCoeff_quasiQuasi_blockBackSub_componentwise_error_and_residual

/--
    fully quasi-triangular (real Schur) variant: source-numbered alias for
    the bundled unconditional elimination-budget backward-error and
    residual endpoint package. -/
alias quasiquasi_sylvesterVecCoeff_blockBackSub_componentwise_error_and_residual_with_budget :=
  sylvesterVecCoeff_quasiQuasi_blockBackSub_componentwise_error_and_residual_with_budget

end Wave16

end NumStability
