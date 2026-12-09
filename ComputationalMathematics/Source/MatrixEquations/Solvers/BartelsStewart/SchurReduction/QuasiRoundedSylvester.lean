import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Equation.Vectorization
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Solvers.QuasiTriangularBartelsStewart.BlockTraversal
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Solvers.QuasiTriangularBartelsStewart.QuasiTriangularSolve
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Solvers.QuasiTriangularBartelsStewart.QuasiTriangularSylvester
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Solvers.TriangularBartelsStewart.RoundedSolve
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.FloatingPoint.Model

/-!
# Quasi Rounded Sylvester

W06 semantic leaf. Whole declaration commands are copied from the frozen C0005 owners; local private notations are expanded at their use sites.
-/

--
--
--
-- quasi-triangular
-- (real Schur) variant, Sylvester level.  Companion endpoint file to
-- the related development: the engine file proved the rounded
-- quasi-triangular block back-substitution model
-- (`flQuasiBlockBackSub_backward_error` and its fully componentwise and
-- residual forms) together with the structural layer identifying the
-- reordered vec/Kronecker coefficient `P = I_n kron R - S^T kron I_m` of
-- The stated relation as a block upper-triangular `nm x nm` system with the same
-- 1 x 1 / 2 x 2 diagonal-block structure as the quasi-triangular factor
-- `R`.  This file instantiates that engine on the Sylvester data and
-- delivers the printed /-shaped statements for the
-- quasi-triangular Bartels-Stewart solve:
--
--  (P + DeltaP) vec(Z^) = vec(C~), with
--           |DeltaP| <= (1+rho) gamma_{nm+9} |P| componentwise under the
--           per-block growth certificates, and unconditionally with the
--           explicit |L||U|-shaped elimination fill-in budget
--           (`sylvesterQuasiGrowthTerm`);
--  |vec(C~) - P vec(Z^)| <= (1+rho) gamma_{nm+9} (|P| |vec(Z^)|)
--           componentwise, and in the printed matrix shape
--           |C~ - R Z^ + Z^ S| <= (1+rho) gamma_{nm+9} (|R||Z^| + |Z^||S|)
--           entrywise,
--
-- for `Z^ = flSylvesterQuasiSchurBlockBackSubSolve`, the computed
-- quasi-triangular block Bartels-Stewart solution of the relation.
--
-- Honest scope (inherited from the engine file):
-- * Schur factors are SUPPLIED (quasi-upper-triangular `R` with adjacent
--   2 x 2 diagonal blocks marked by `dblR`, upper-triangular `S`), as in
--   the printed setting; errors in computing the real Schur decompositions
--   or the transformed right-hand side belong to the relation and are not
--   modeled here.  `C~` is an arbitrary supplied right-hand side.
-- * The 2 x 2 diagonal blocks are solved by GE WITHOUT pivoting.  The
--   hypotheses are the honest per-block completion certificates the engine
--   takes: diagonal separation `R_ii /= S_kk` on every row `i` that is not
--   the bottom row of a marked block (the scalar pivots and the block
--   first pivots), and a nonzero COMPUTED second pivot for every marked
--   shifted 2 x 2 block.  Nothing is smuggled.
-- * GE is not componentwise backward stable relative to `|P|` alone: the
--   unconditional budget carries the explicit per-block elimination
--   fill-in (the `n = 2` instance of the printed `|L^||U^|` budget of
--   transported to the product index as
--   `sylvesterQuasiGrowthTerm`).  The printed fully componentwise shape
--   takes the standard per-block growth certificates
--   `|R_{i,i+1}| |R_{i+1,i}| <= rho |R_ii - S_kk| |R_{i+1,i+1} - S_kk|`
--   as an explicit hypothesis and carries the explicit `(1+rho)` factor.
-- * The printed unspecified constant `c_{m,n} u` is realized as the
--   explicit same-gamma-class envelope `gamma_{nm+9}`, the engine envelope
--   `gamma_{N+9}` at `N = nm`: fold accumulation on at most `nm`
--   terms composed with the 9-operation 2 x 2 kernel envelope `gamma_9`.
--   We do not claim the printed letter constant.
-- * Only the mixed case "R quasi-triangular, S strictly triangular" is
--   delivered; a 2 x 2 block of `S` couples unknown columns at rank
--   distance `m`, so the fully quasi-quasi case needs the interleaved
--   two-column ordering with diagonal blocks of size up to 4 and remains
--   open (see the engine file header).



namespace NumStability

namespace Wave15

open scoped BigOperators

-- ============================================================
-- The transported per-entry elimination fill-in budget
-- ============================================================


















-- ============================================================
-- Transport of the engine hypotheses through the index equivalence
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

/--
    quasi-triangular (real Schur) variant: source-numbered alias for the
    induced product-index adjacent-pair marking used by the rounded
    quasi-triangular block substitution. -/
alias quasi_sylvesterQuasiPairing_isQuasiBlockPairing :=
  sylvesterQuasiPairing_isQuasiBlockPairing

/--
    quasi-triangular (real Schur) variant: source-numbered alias for decoding
    a marked product-index block into the corresponding `2 x 2` diagonal block
    of the reordered vec/Kronecker coefficient. -/
alias quasi_sylvesterQuasiPairing_block_decode :=
  sylvesterQuasiPairing_block_decode

/--
    quasi-triangular (real Schur) variant: source-numbered alias for the
    same-column off-diagonal entries of the vec/Kronecker Sylvester
    coefficient used when decoding marked `2 x 2` product-index blocks. -/
alias quasi_sylvesterVecCoeff_same_col_apply :=
  sylvesterVecCoeff_same_col_apply

/--
    quasi-triangular (real Schur) variant: source-numbered alias for
    transporting the non-bottom-row condition through the Bartels-Stewart
    product-index order. -/
alias quasi_sylvesterQuasiPairing_notSecond_decode :=
  sylvesterQuasiPairing_notSecond_decode

/--
    quasi-triangular (real Schur) variant: source-numbered alias for the
    generic zero theorem of the reordered vec/Kronecker coefficient below the
    marked block diagonal. -/
alias quasi_sylvesterQuasiSchurBackSubCoeff_eq_zero :=
  sylvesterQuasiSchurBackSubCoeff_eq_zero

/--
    quasi-triangular (real Schur) variant: source-numbered alias for the
    below-subdiagonal zero pattern of the reordered vec/Kronecker coefficient
    used by the rounded block substitution. -/
alias quasi_sylvesterQuasiSchurBackSubCoeff_below_subdiag_zero :=
  sylvesterQuasiSchurBackSubCoeff_below_subdiag_zero

/--
    quasi-triangular (real Schur) variant: source-numbered alias for the
    off-block first-subdiagonal zero pattern of the reordered vec/Kronecker
    coefficient used by the rounded block substitution. -/
alias quasi_sylvesterQuasiSchurBackSubCoeff_subdiag_zero :=
  sylvesterQuasiSchurBackSubCoeff_subdiag_zero

/--
    quasi-triangular (real Schur) variant: source-numbered alias for the
    combined zero pattern below the marked block diagonal of the reordered
    vec/Kronecker coefficient. -/
alias quasi_sylvesterQuasiSchurBackSubCoeff_below_markedBlock_zero :=
  sylvesterQuasiSchurBackSubCoeff_below_markedBlock_zero

/--
    quasi-triangular (real Schur) variant: source-numbered alias for transport
    of the scalar and first-block-pivot separation certificate to the reordered
    coefficient. -/
alias quasi_sylvesterQuasiSchurBackSubCoeff_pivot_ne_zero :=
  sylvesterQuasiSchurBackSubCoeff_pivot_ne_zero

/--
    quasi-triangular (real Schur) variant: source-numbered alias for transport
    of the computed second-pivot certificate for each marked shifted `2 x 2`
    block. -/
alias quasi_sylvesterQuasiSchurBackSubCoeff_secondPivot_ne_zero :=
  sylvesterQuasiSchurBackSubCoeff_secondPivot_ne_zero

/-- with growth
    control: source-numbered alias for transport of the marked-block growth
    certificate that collapses the explicit GE fill-in into the componentwise
    `(1 + rho)` budget. -/
alias quasi_sylvesterQuasiSchurBackSubCoeff_growth :=
  sylvesterQuasiSchurBackSubCoeff_growth

/--
    quasi-triangular (real Schur) variant: source-numbered alias for the
    vectorized/matrix bookkeeping of the computed rounded quasi-triangular
    Schur solve. -/
alias quasi_vec_flSylvesterQuasiSchurBlockBackSubSolve :=
  vec_flSylvesterQuasiSchurBlockBackSubSolve

























































end Wave15

end NumStability
