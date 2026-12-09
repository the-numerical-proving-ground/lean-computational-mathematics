import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.BackwardError.Specification
import ComputationalMathematics.Algorithms.MatrixEquations.Sylvester.Equation.Basic
import ComputationalMathematics.Analysis.MatrixAlgebra

/-!
# Residual Decomposition

W05 semantic leaf. Declaration commands are copied byte-identically from the frozen C0004 owners.
-/

-- Algorithms/Sylvester/SylvesterSpec.lean
--
-- Definitions and basic properties for the Sylvester equation AX - XB = C
-- Core definitions: sylvesterResidual, SepLowerBound,
-- IsSymmetric, lyapunovOp, and the residual bound (.











namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius

-- ============================================================
-- The Sylvester equation: AX - XB = C (
-- ============================================================



















-- ============================================================
-- Separation function (
-- ============================================================

























































-- ============================================================
-- Symmetric matrices and Lyapunov equation
-- ============================================================








































-- ============================================================
-- Normwise backward error definition (
-- ============================================================








































-- ============================================================
-- Residual bound (
-- ============================================================



















/-- source-numbered
    alias for the residual decomposition induced by backward perturbations. -/
alias matrixEquationResidual_decomposition := residual_decomposition









































































end NumStability
