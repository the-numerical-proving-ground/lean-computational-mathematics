import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Factorization.Spec
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Solve.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.RankGeometry
import ComputationalMathematics.Algorithms.LinearSystems.QR.GramSchmidt
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Projectors.ComplementNorm.ProjectorNorm
import ComputationalMathematics.Analysis.Conditioning.LinearSystems.InversePerturbation
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Normwise
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.PerturbationTheory
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.OrthogonalFactorizations.ElementaryTransformations
import ComputationalMathematics.Source.LeastSquares.BackwardError.QR.QRSolve
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.ComponentwiseForwardError.EquationClosure
import ComputationalMathematics.Source.LeastSquares.Underdetermined.NormwiseForwardError.EquationClosure
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Scaling

/-!
# Projector Norm

W04 semantic leaf; declaration commands are preserved byte-for-byte from C0006.
-/

/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/

--
-- The exact norm of the complementary Moore--Penrose domain projector.




namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius





























































/-- In the square branch, a right inverse makes the complementary domain
    projector identically zero. -/
theorem complement_projector_eq_zero_of_square
    {n : Nat} (A Aplus : Fin n -> Fin n -> Real)
    (hRight : rectMatMul A Aplus = idMatrix n) :
    lsAugmentedProjectionBlock Aplus A = 0 := by
  have hLeft : rectMatMul Aplus A = idMatrix n :=
    square_left_inverse A Aplus hRight
  rw [lsAugmentedProjectionBlock_eq_complement A Aplus, hLeft]
  ext i j
  simp















































/-- Exact source radius as a repository-native `rectOpNorm2Le` certificate.
    This is the common adapter for the projector steps in the relation. -/
theorem complement_projector_rectOpNorm2Le_exact
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A)) :
    rectOpNorm2Le (lsAugmentedProjectionBlock Aplus A)
      (projectorFactor m n) :=
  complement_projector_rectOpNorm2Le
    A Aplus hmn hRight hSym

/-- Literal `I - Aplus*A` form of the exact rectangular operator certificate. -/
theorem projector_complement_rectOpNorm2Le_exact
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A)) :
    rectOpNorm2Le
        (fun i j => idMatrix n i j - rectMatMul Aplus A i j)
      (projectorFactor m n) := by
  rw [← lsAugmentedProjectionBlock_eq_complement A Aplus]
  exact complement_projector_rectOpNorm2Le_exact
    A Aplus hmn hRight hSym

/-- The exact norm represented by the repository's complexified Euclidean
    operator norm: zero when `m = n`, and one when `m < n`. -/
theorem complement_projector_complexMatrixOp2_eq_projectorFactor
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A)) :
    complexMatrixOp2
        (realRectToCMatrix (lsAugmentedProjectionBlock Aplus A)) =
      projectorFactor m n := by
  by_cases heq : m = n
  · subst n
    have hQzero : lsAugmentedProjectionBlock Aplus A = 0 :=
      complement_projector_eq_zero_of_square A Aplus hRight
    have hupper :
        complexMatrixOp2
            (realRectToCMatrix (lsAugmentedProjectionBlock Aplus A)) <= 0 := by
      apply complexMatrixOp2_realRectToCMatrix_le_of_rectOpNorm2Le
        (lsAugmentedProjectionBlock Aplus A) le_rfl
      rw [hQzero]
      intro x
      have hzero :
          rectMatMulVec (0 : Fin m -> Fin m -> Real) x =
            (fun _ : Fin m => 0) := by
        funext i
        simp [rectMatMulVec]
      rw [hzero, vecNorm2_zero]
      simp
    have hopzero :
        complexMatrixOp2
            (realRectToCMatrix (lsAugmentedProjectionBlock Aplus A)) = 0 :=
      le_antisymm hupper (complexMatrixOp2_nonneg _)
    simpa [projectorFactor] using hopzero
  · have hlt : m < n := lt_of_le_of_ne hmn heq
    have hminNat : Nat.min 1 (n - m) = 1 :=
      Nat.min_eq_left (Nat.sub_pos_of_lt hlt)
    have hmin : ((Nat.min 1 (n - m) : Nat) : Real) = 1 := by
      exact_mod_cast hminNat
    have hcontractive :
        rectOpNorm2Le (lsAugmentedProjectionBlock Aplus A) 1 := by
      simpa [projectorFactor, hmin] using
        complement_projector_rectOpNorm2Le_exact
          A Aplus hmn hRight hSym
    have hupper :
        complexMatrixOp2
            (realRectToCMatrix (lsAugmentedProjectionBlock Aplus A)) <= 1 :=
      complexMatrixOp2_realRectToCMatrix_le_of_rectOpNorm2Le
        (lsAugmentedProjectionBlock Aplus A) (by norm_num) hcontractive
    have hlower :
        1 <= complexMatrixOp2
          (realRectToCMatrix (lsAugmentedProjectionBlock Aplus A)) :=
      one_le_complement_projector_complexMatrixOp2_of_lt
        A Aplus hlt
    have hopone :
        complexMatrixOp2
            (realRectToCMatrix (lsAugmentedProjectionBlock Aplus A)) = 1 :=
      le_antisymm hupper hlower
    simpa [projectorFactor, hmin] using hopone













/-- Complexified exact-operator-norm form of the equality immediately before
-/
theorem projector_complement_complexMatrixOp2_eq_min_one_sub
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A)) :
    complexMatrixOp2
        (realRectToCMatrix
          (fun i j => idMatrix n i j - rectMatMul Aplus A i j)) =
      ((Nat.min 1 (n - m) : Nat) : Real) := by
  have h :=
    complement_projector_complexMatrixOp2_eq_projectorFactor
      A Aplus hmn hRight hSym
  rw [lsAugmentedProjectionBlock_eq_complement A Aplus] at h
  simpa [projectorFactor] using h

/-- equality immediately preceding:

    `||I - Aplus*A||_2 = min {1, n-m}`.

    The left side is the repository's exact real square operator `2`-norm. -/
theorem projector_complement_opNorm2_eq_min_one_sub
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A)) :
    opNorm2 (fun i j => idMatrix n i j - rectMatMul Aplus A i j) =
      ((Nat.min 1 (n - m) : Nat) : Real) := by
  rw [opNorm2_eq_complexMatrixOp2_realRectToCMatrix]
  exact projector_complement_complexMatrixOp2_eq_min_one_sub
    A Aplus hmn hRight hSym

/-- Moore--Penrose adapter matching the supplied-pseudoinverse hypotheses of
    the equation development. -/
theorem projector_complement_opNorm2_eq_min_one_sub_of_moorePenrose
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hMP : RectMoorePenrosePseudoinverse m n A Aplus) :
    opNorm2 (fun i j => idMatrix n i j - rectMatMul Aplus A i j) =
      ((Nat.min 1 (n - m) : Nat) : Real) :=
  projector_complement_opNorm2_eq_min_one_sub
    A Aplus hmn hRight hMP.domain_projection_symmetric

/-- Canonical Gram-pseudoinverse version used by the source-facing and
    The stated relation endpoints. -/
theorem projector_complement_opNorm2_eq_min_one_sub_of_gram_det_ne_zero
    {m n : Nat} (A : Fin m -> Fin n -> Real) (hmn : m <= n)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0) :
    opNorm2
        (fun i j => idMatrix n i j -
          rectMatMul (undetAplusOfGramNonsingInv A) A i j) =
      ((Nat.min 1 (n - m) : Nat) : Real) :=
  projector_complement_opNorm2_eq_min_one_sub_of_moorePenrose
    A (undetAplusOfGramNonsingInv A) hmn
    (rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
      A hdet)
    (rect_moore_penrose_of_gram_det_ne_zero A hdet)

/-- On a nonempty domain, the source factor is not merely an admissible
    `rectOpNorm2Le` radius: it is the least such radius. -/
theorem complement_projector_rectOpNorm2Le_iff
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (hmn : m <= n) (hn : 0 < n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A)) {c : Real} :
    rectOpNorm2Le (lsAugmentedProjectionBlock Aplus A) c ↔
      projectorFactor m n <= c := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Q : Fin n -> Fin n -> Real := lsAugmentedProjectionBlock Aplus A
  have hEq :
      complexMatrixOp2 (realRectToCMatrix Q) =
        projectorFactor m n := by
    simpa [Q] using
      complement_projector_complexMatrixOp2_eq_projectorFactor
        A Aplus hmn hRight hSym
  constructor
  · intro hQc
    have hc : 0 <= c := rectOpNorm2Le_radius_nonneg Q hQc
    have hop : complexMatrixOp2 (realRectToCMatrix Q) <= c :=
      complexMatrixOp2_realRectToCMatrix_le_of_rectOpNorm2Le Q hc hQc
    rw [hEq] at hop
    exact hop
  · intro hfactor
    apply rectOpNorm2Le_of_complexMatrixOp2_realRectToCMatrix_le Q
    rw [hEq]
    exact hfactor



















/-- Exact operator-norm adapter named for the equation projector
    certificate that it strengthens. -/
theorem complement_projector_complexMatrixOp2_eq
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A)) :
    complexMatrixOp2
        (realRectToCMatrix (lsAugmentedProjectionBlock Aplus A)) =
      projectorFactor m n :=
  complement_projector_complexMatrixOp2_eq_projectorFactor
    A Aplus hmn hRight hSym

end NumStability
