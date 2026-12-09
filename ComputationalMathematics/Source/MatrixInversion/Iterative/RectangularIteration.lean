import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Solvers.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Specifications.UnderdeterminedSpec
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.SeminormalForm.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.BackwardError.Symmetrization.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.ComponentwiseSensitivity.ComponentwisePerturbation.UnderdeterminedSpec

/-!
# Rectangular Schulz iteration

This module formalizes the exact algebraic core of the parallel matrix-inverse
iteration in. It intentionally separates that exact
core from the source's spectral-norm initializer criterion, which is closed in
the companion module
`ComputationalMathematics.Source.MatrixInversion.Iterative.SpectralConvergence`.
-/

namespace NumStability.MatrixInverseAnalysis

open NumStability

private theorem matrixOf_matMul (n : ℕ)
    (A B : Fin n → Fin n → ℝ) :
    Matrix.of (matMul n A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp [matMul, Matrix.mul_apply]

private theorem matrixOf_idMatrix (n : ℕ) :
    Matrix.of (idMatrix n) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp [idMatrix, Matrix.one_apply]

private theorem matrixOf_sub (n : ℕ)
    (A B : Fin n → Fin n → ℝ) :
    Matrix.of (fun i j => A i j - B i j) = Matrix.of A - Matrix.of B := rfl

private theorem matrixOf_two_id (n : ℕ) :
    Matrix.of (fun i j => 2 * idMatrix n i j) =
      (1 : Matrix (Fin n) (Fin n) ℝ) + 1 := by
  ext i j
  by_cases h : i = j
  · simp [idMatrix, h]
    norm_num
  · simp [idMatrix, h]

private theorem matrixOf_rectMatMul {m n p : ℕ}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin p → ℝ) :
    Matrix.of (rectMatMul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp [rectMatMul, Matrix.mul_apply]

private theorem rectMatMul_eq_matMul (n : ℕ)
    (A B : Fin n → Fin n → ℝ) :
    rectMatMul A B = matMul n A B := rfl

private theorem rectMatMul_two_id_right {m n : ℕ}
    (A : Fin m → Fin n → ℝ) :
    rectMatMul A (fun i j => 2 * idMatrix n i j) =
      fun i j => 2 * A i j := by
  ext i j
  unfold rectMatMul idMatrix
  simp [Finset.mem_univ]
  ring

private theorem rectMatMul_two_id_left {m n : ℕ}
    (A : Fin m → Fin n → ℝ) :
    rectMatMul (fun i j => 2 * idMatrix m i j) A =
      fun i j => 2 * A i j := by
  ext i j
  unfold rectMatMul idMatrix
  simp [Finset.mem_univ]

/-! ## Rectangular source surface -/

/-- One rectangular Schulz step.  For `A : m x n`, its inverse iterate has
shape `X : n x m`. -/
noncomputable def rectSchulzStep {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    Fin n → Fin m → ℝ :=
  rectMatMul X
    (fun i j => 2 * idMatrix m i j - rectMatMul A X i j)

/-- Rectangular Schulz iterates starting from `X0 : n x m`. -/
noncomputable def rectSchulzIter {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X0 : Fin n → Fin m → ℝ) :
    ℕ → (Fin n → Fin m → ℝ)
  | 0 => X0
  | k + 1 => rectSchulzStep A (rectSchulzIter A X0 k)

/-- Rectangular left residual `I_m - A X`. -/
noncomputable def rectSchulzLeftResidual {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    Fin m → Fin m → ℝ :=
  fun i j => idMatrix m i j - rectMatMul A X i j

/-- Rectangular right residual `I_n - X A`. -/
noncomputable def rectSchulzRightResidual {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => idMatrix n i j - rectMatMul X A i j

/-- The source initializer `X0 = alpha A^T` for a rectangular matrix. -/
noncomputable def rectSchulzTransposeInitializer {m n : ℕ}
    (alpha : ℝ) (A : Fin m → Fin n → ℝ) : Fin n → Fin m → ℝ :=
  fun i j => alpha * A j i

/-- The two initial residuals are `I_m-alpha A A^T` and
`I_n-alpha A^T A`. -/
theorem rectSchulzResiduals_transposeInitializer {m n : ℕ}
    (alpha : ℝ) (A : Fin m → Fin n → ℝ) :
    rectSchulzLeftResidual A
        (rectSchulzTransposeInitializer alpha A) =
        (fun i j => idMatrix m i j -
          alpha * rectMatMul A (fun i j => A j i) i j) ∧
      rectSchulzRightResidual A
        (rectSchulzTransposeInitializer alpha A) =
        (fun i j => idMatrix n i j -
          alpha * rectMatMul (fun i j => A j i) A i j) := by
  constructor <;> ext i j
  · simp only [rectSchulzLeftResidual,
      rectSchulzTransposeInitializer, rectMatMul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp only [rectSchulzRightResidual,
      rectSchulzTransposeInitializer, rectMatMul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

private theorem matrixOf_two_id_sub_rectMatMul {d p : ℕ}
    (A : Fin d → Fin p → ℝ) (B : Fin p → Fin d → ℝ) :
    Matrix.of (fun i j => 2 * idMatrix d i j - rectMatMul A B i j) =
      (1 + 1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.of A * Matrix.of B := by
  rw [matrixOf_sub, matrixOf_two_id,
    matrixOf_rectMatMul]

private theorem matrixOf_rectSchulzStep {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    Matrix.of (rectSchulzStep A X) =
      Matrix.of X * ((1 + 1) - Matrix.of A * Matrix.of X) := by
  unfold rectSchulzStep
  rw [matrixOf_rectMatMul,
    matrixOf_two_id_sub_rectMatMul]

private theorem matrixOf_rectLeftResidual {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    Matrix.of (rectSchulzLeftResidual A X) =
      1 - Matrix.of A * Matrix.of X := by
  ext i j
  simp [rectSchulzLeftResidual, rectMatMul, Matrix.mul_apply,
    idMatrix, Matrix.one_apply]

private theorem matrixOf_rectRightResidual {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    Matrix.of (rectSchulzRightResidual A X) =
      1 - Matrix.of X * Matrix.of A := by
  ext i j
  simp [rectSchulzRightResidual, rectMatMul, Matrix.mul_apply,
    idMatrix, Matrix.one_apply]

/-- The two printed rectangular step forms agree. -/
theorem rectSchulzStep_eq_left_form {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    rectSchulzStep A X =
      rectMatMul
        (fun i j => 2 * idMatrix n i j - rectMatMul X A i j) X := by
  unfold rectSchulzStep
  rw [rectMatMul_sub_right, rectMatMul_two_id_right,
    rectMatMul_sub_left, rectMatMul_two_id_left,
    rectMatMul_assoc]

/-- One rectangular Schulz step squares the `m x m` left residual. -/
theorem rectSchulzLeftResidual_step {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    rectSchulzLeftResidual A (rectSchulzStep A X) =
      rectMatMul (rectSchulzLeftResidual A X)
        (rectSchulzLeftResidual A X) := by
  change Matrix.of
      (rectSchulzLeftResidual A (rectSchulzStep A X)) =
    Matrix.of (rectMatMul (rectSchulzLeftResidual A X)
      (rectSchulzLeftResidual A X))
  rw [matrixOf_rectLeftResidual, matrixOf_rectSchulzStep,
    matrixOf_rectMatMul, matrixOf_rectLeftResidual]
  rw [← Matrix.mul_assoc]
  set B : Matrix (Fin m) (Fin m) ℝ := Matrix.of A * Matrix.of X
  change 1 - B * (1 + 1 - B) = (1 - B) * (1 - B)
  noncomm_ring

/-- One rectangular Schulz step squares the `n x n` right residual. -/
theorem rectSchulzRightResidual_step {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X : Fin n → Fin m → ℝ) :
    rectSchulzRightResidual A (rectSchulzStep A X) =
      rectMatMul (rectSchulzRightResidual A X)
        (rectSchulzRightResidual A X) := by
  rw [rectSchulzStep_eq_left_form]
  change Matrix.of (rectSchulzRightResidual A
      (rectMatMul
        (fun i j => 2 * idMatrix n i j - rectMatMul X A i j) X)) =
    Matrix.of (rectMatMul (rectSchulzRightResidual A X)
      (rectSchulzRightResidual A X))
  simp only [matrixOf_rectRightResidual,
    matrixOf_rectMatMul,
    matrixOf_two_id_sub_rectMatMul]
  rw [Matrix.mul_assoc]
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of X * Matrix.of A
  change 1 - (1 + 1 - B) * B = (1 - B) * (1 - B)
  noncomm_ring

/-! ## Square specialization and convergence support -/

/-- One Schulz inverse-iteration step in the first printed form
`X (2I - A X)`. -/
noncomputable def schulzStep (n : ℕ)
    (A X : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  matMul n X (fun i j => 2 * idMatrix n i j - matMul n A X i j)

/-- The Schulz iterates starting from `X0`. -/
noncomputable def schulzIter (n : ℕ)
    (A X0 : Fin n → Fin n → ℝ) : ℕ → (Fin n → Fin n → ℝ)
  | 0 => X0
  | k + 1 => schulzStep n A (schulzIter n A X0 k)

/-- Left residual `I - A X`. -/
noncomputable def schulzLeftResidual (n : ℕ)
    (A X : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => idMatrix n i j - matMul n A X i j

/-- Right residual `I - X A`. -/
noncomputable def schulzRightResidual (n : ℕ)
    (A X : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => idMatrix n i j - matMul n X A i j

/-- The source's recommended starting matrix `X0 = alpha Aᵀ`, specialized to
the square-matrix surface used throughout this development. -/
noncomputable def schulzTransposeInitializer (n : ℕ) (alpha : ℝ)
    (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => alpha * A j i

/-- The left residual of `X0 = alpha Aᵀ` is exactly `I - alpha A Aᵀ`. -/
theorem schulzLeftResidual_transposeInitializer (n : ℕ) (alpha : ℝ)
    (A : Fin n → Fin n → ℝ) :
    schulzLeftResidual n A
        (schulzTransposeInitializer n alpha A) =
      fun i j => idMatrix n i j -
        alpha * matMul n A (fun i j => A j i) i j := by
  ext i j
  simp only [schulzLeftResidual, schulzTransposeInitializer,
    matMul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem matrixOf_schulzStep (n : ℕ)
    (A X : Fin n → Fin n → ℝ) :
    Matrix.of (schulzStep n A X) =
      Matrix.of X * ((1 + 1) - Matrix.of A * Matrix.of X) := by
  unfold schulzStep
  rw [matrixOf_matMul, matrixOf_sub,
    matrixOf_two_id, matrixOf_matMul]

private theorem matrixOf_leftResidual (n : ℕ)
    (A X : Fin n → Fin n → ℝ) :
    Matrix.of (schulzLeftResidual n A X) =
      1 - Matrix.of A * Matrix.of X := by
  ext i j
  simp [schulzLeftResidual, matMul, Matrix.mul_apply, idMatrix,
    Matrix.one_apply]

private theorem matrixOf_rightResidual (n : ℕ)
    (A X : Fin n → Fin n → ℝ) :
    Matrix.of (schulzRightResidual n A X) =
      1 - Matrix.of X * Matrix.of A := by
  ext i j
  simp [schulzRightResidual, matMul, Matrix.mul_apply, idMatrix,
    Matrix.one_apply]

/-- The two forms printed for a Schulz step agree:
`X (2I - A X) = (2I - X A) X`. -/
theorem schulzStep_eq_left_form (n : ℕ)
    (A X : Fin n → Fin n → ℝ) :
    schulzStep n A X =
      matMul n (fun i j => 2 * idMatrix n i j - matMul n X A i j) X := by
  change Matrix.of (schulzStep n A X) =
    Matrix.of (matMul n (fun i j => 2 * idMatrix n i j - matMul n X A i j) X)
  rw [matrixOf_schulzStep, matrixOf_matMul,
    matrixOf_sub, matrixOf_two_id,
    matrixOf_matMul]
  noncomm_ring

/-- One Schulz step squares the left residual. -/
theorem schulzLeftResidual_step (n : ℕ)
    (A X : Fin n → Fin n → ℝ) :
    schulzLeftResidual n A (schulzStep n A X) =
      matMul n (schulzLeftResidual n A X)
        (schulzLeftResidual n A X) := by
  change Matrix.of (schulzLeftResidual n A (schulzStep n A X)) =
    Matrix.of (matMul n (schulzLeftResidual n A X)
      (schulzLeftResidual n A X))
  rw [matrixOf_leftResidual, matrixOf_schulzStep,
    matrixOf_matMul, matrixOf_leftResidual]
  noncomm_ring

/-- One Schulz step squares the right residual. -/
theorem schulzRightResidual_step (n : ℕ)
    (A X : Fin n → Fin n → ℝ) :
    schulzRightResidual n A (schulzStep n A X) =
      matMul n (schulzRightResidual n A X)
        (schulzRightResidual n A X) := by
  rw [schulzStep_eq_left_form]
  change Matrix.of (schulzRightResidual n A
      (matMul n (fun i j => 2 * idMatrix n i j - matMul n X A i j) X)) =
    Matrix.of (matMul n (schulzRightResidual n A X)
      (schulzRightResidual n A X))
  rw [matrixOf_rightResidual, matrixOf_matMul,
    matrixOf_sub, matrixOf_two_id,
    matrixOf_matMul, matrixOf_matMul,
    matrixOf_rightResidual]
  noncomm_ring

/-- Powers of one matrix add their exponents.  This local bridge matches the
repository's recursive `matPow` with the product needed by the Schulz proof. -/
theorem matPow_add (n : ℕ) (E : Fin n → Fin n → ℝ) (a b : ℕ) :
    matPow n E (a + b) = matMul n (matPow n E a) (matPow n E b) := by
  induction b with
  | zero => simp [matPow_zero, matMul_id_right]
  | succ b ih =>
      rw [Nat.add_succ, matPow_succ_right, ih, matPow_succ_right,
        matMul_assoc]

/-- Rectangular Schulz left residuals satisfy
`I_m-A X_k=(I_m-A X_0)^(2^k)`. -/
theorem rectSchulzLeftResidual_iter {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X0 : Fin n → Fin m → ℝ) (k : ℕ) :
    rectSchulzLeftResidual A (rectSchulzIter A X0 k) =
      matPow m (rectSchulzLeftResidual A X0) (2 ^ k) := by
  induction k with
  | zero => simp [rectSchulzIter, matPow_one]
  | succ k ih =>
      rw [rectSchulzIter, rectSchulzLeftResidual_step,
        rectMatMul_eq_matMul, ih, ← matPow_add]
      congr 2
      simp

/-- Rectangular Schulz right residuals satisfy
`I_n-X_k A=(I_n-X_0 A)^(2^k)`. -/
theorem rectSchulzRightResidual_iter {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (X0 : Fin n → Fin m → ℝ) (k : ℕ) :
    rectSchulzRightResidual A (rectSchulzIter A X0 k) =
      matPow n (rectSchulzRightResidual A X0) (2 ^ k) := by
  induction k with
  | zero => simp [rectSchulzIter, matPow_one]
  | succ k ih =>
      rw [rectSchulzIter, rectSchulzRightResidual_step,
        rectMatMul_eq_matMul, ih, ← matPow_add]
      congr 2
      simp

/-! ## Moore--Penrose support identities

These exact identities isolate the nullspace issue in the rectangular source
claim. The canonical `.SpectralConvergence` companion combines them with
right-Gram spectral decay and a canonical Moore--Penrose construction.
-/

/-- A Moore--Penrose certificate implies `A^T (A Aplus) = A^T`.  This is the
base support identity for the printed initializer `alpha A^T`. -/
theorem rectMoorePenrose_transpose_mul_rangeProjection {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (Aplus : Fin n → Fin m → ℝ)
    (hMP : RectMoorePenrosePseudoinverse m n A Aplus) :
    rectMatMul (finiteTranspose A) (rectMatMul A Aplus) =
      finiteTranspose A := by
  ext i j
  calc
    rectMatMul (finiteTranspose A) (rectMatMul A Aplus) i j =
        ∑ k : Fin m, A k i * rectMatMul A Aplus k j := by
          rfl
    _ = ∑ k : Fin m, rectMatMul A Aplus j k * A k i := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hMP.range_projection_symmetric k j]
          ring
    _ = rectMatMul (rectMatMul A Aplus) A j i := by
          rfl
    _ = A j i := by rw [hMP.reproduces_matrix]
    _ = finiteTranspose A i j := by rfl

/-- Every iterate from `X0 = alpha A^T` is supported on the range projector
`A Aplus`: `X_k (A Aplus) = X_k`. -/
theorem rectSchulzIter_mul_rangeProjection {m n : ℕ}
    (alpha : ℝ) (A : Fin m → Fin n → ℝ)
    (Aplus : Fin n → Fin m → ℝ)
    (hMP : RectMoorePenrosePseudoinverse m n A Aplus) (k : ℕ) :
    rectMatMul
        (rectSchulzIter A
          (rectSchulzTransposeInitializer alpha A) k)
        (rectMatMul A Aplus) =
      rectSchulzIter A
        (rectSchulzTransposeInitializer alpha A) k := by
  induction k with
  | zero =>
      have hAtP :=
        rectMoorePenrose_transpose_mul_rangeProjection A Aplus hMP
      change rectMatMul
          (rectSchulzTransposeInitializer alpha A)
          (rectMatMul A Aplus) =
        rectSchulzTransposeInitializer alpha A
      ext i j
      have hentry := congrFun (congrFun hAtP i) j
      calc
        rectMatMul (rectSchulzTransposeInitializer alpha A)
            (rectMatMul A Aplus) i j =
            alpha * rectMatMul (finiteTranspose A)
              (rectMatMul A Aplus) i j := by
                unfold rectMatMul rectSchulzTransposeInitializer
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro x _
                simp [finiteTranspose]
                ring
        _ = alpha * finiteTranspose A i j := by rw [hentry]
        _ = rectSchulzTransposeInitializer alpha A i j := by rfl
  | succ k ih =>
      let X := rectSchulzIter A
        (rectSchulzTransposeInitializer alpha A) k
      let Q : Fin n → Fin n → ℝ :=
        fun i j => 2 * idMatrix n i j - rectMatMul X A i j
      calc
        rectMatMul
            (rectSchulzIter A
              (rectSchulzTransposeInitializer alpha A) (k + 1))
            (rectMatMul A Aplus) =
            rectMatMul (rectMatMul Q X) (rectMatMul A Aplus) := by
              rw [rectSchulzIter,
                rectSchulzStep_eq_left_form]
        _ = rectMatMul Q
              (rectMatMul X (rectMatMul A Aplus)) :=
                rectMatMul_assoc Q X (rectMatMul A Aplus)
        _ = rectMatMul Q X := by
              rw [show rectMatMul X (rectMatMul A Aplus) = X by
                simpa [X] using ih]
        _ = rectSchulzIter A
              (rectSchulzTransposeInitializer alpha A) (k + 1) := by
                rw [rectSchulzIter]
                exact (rectSchulzStep_eq_left_form A X).symm

/-- Exact rectangular error identity
`Aplus-X_k = (I-X_k A) Aplus` for a Moore--Penrose target.  The identity
explains why the residual eigenvalue `1` on `ker A` is harmless: its product
with `Aplus` is killed by the support invariant above. -/
theorem rectMoorePenrose_sub_iter_eq_rightResidual_mul {m n : ℕ}
    (alpha : ℝ) (A : Fin m → Fin n → ℝ)
    (Aplus : Fin n → Fin m → ℝ)
    (hMP : RectMoorePenrosePseudoinverse m n A Aplus) (k : ℕ) :
    (fun i j => Aplus i j -
        rectSchulzIter A
          (rectSchulzTransposeInitializer alpha A) k i j) =
      rectMatMul
        (rectSchulzRightResidual A
          (rectSchulzIter A
            (rectSchulzTransposeInitializer alpha A) k))
        Aplus := by
  let X := rectSchulzIter A
    (rectSchulzTransposeInitializer alpha A) k
  have hsupport : rectMatMul X (rectMatMul A Aplus) = X := by
    simpa [X] using
      rectSchulzIter_mul_rangeProjection alpha A Aplus hMP k
  have hsupportM :
      Matrix.of X * (Matrix.of A * Matrix.of Aplus) = Matrix.of X := by
    rw [← matrixOf_rectMatMul, ← matrixOf_rectMatMul,
      hsupport]
  change Matrix.of Aplus - Matrix.of X =
    Matrix.of (rectMatMul (rectSchulzRightResidual A X) Aplus)
  rw [matrixOf_rectMatMul,
    matrixOf_rectRightResidual, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, hsupportM]

/-- Exact left-residual formula for the Schulz iterates:
`I - A X_k = (I - A X_0)^(2^k)`. -/
theorem schulzLeftResidual_iter (n : ℕ)
    (A X0 : Fin n → Fin n → ℝ) (k : ℕ) :
    schulzLeftResidual n A (schulzIter n A X0 k) =
      matPow n (schulzLeftResidual n A X0) (2 ^ k) := by
  induction k with
  | zero => simp [schulzIter, matPow_one]
  | succ k ih =>
      rw [schulzIter, schulzLeftResidual_step, ih,
        ← matPow_add]
      congr 2
      simp

/-- Exact right-residual formula for the Schulz iterates:
`I - X_k A = (I - X_0 A)^(2^k)`. -/
theorem schulzRightResidual_iter (n : ℕ)
    (A X0 : Fin n → Fin n → ℝ) (k : ℕ) :
    schulzRightResidual n A (schulzIter n A X0 k) =
      matPow n (schulzRightResidual n A X0) (2 ^ k) := by
  induction k with
  | zero => simp [schulzIter, matPow_one]
  | succ k ih =>
      rw [schulzIter, schulzRightResidual_step, ih,
        ← matPow_add]
      congr 2
      simp

/-- A matrix power sampled at the Schulz exponents `2^k` tends entrywise to
zero whenever its infinity norm is strictly below one.  This is a convenient
repository-level sufficient condition, not a replacement for the statement
sharper spectral-2-norm initializer criterion. -/
theorem matPow_twoPow_entry_tendsto_zero_of_infNorm_lt_one
    {n : ℕ} (hn : 0 < n) (E : Fin n → Fin n → ℝ)
    (hcontract : infNorm E < 1) (i j : Fin n) :
    Filter.Tendsto (fun k => matPow n E (2 ^ k) i j)
      Filter.atTop (nhds 0) := by
  have hentry : ∀ k : ℕ,
      ‖matPow n E (2 ^ k) i j‖ ≤ infNorm E ^ (2 ^ k) := by
    intro k
    rw [Real.norm_eq_abs]
    calc
      |matPow n E (2 ^ k) i j| ≤
          ∑ l : Fin n, |matPow n E (2 ^ k) i l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (matPow n E (2 ^ k) i l))
          (Finset.mem_univ j)
      _ ≤ infNorm (matPow n E (2 ^ k)) := row_sum_le_infNorm _ _
      _ ≤ infNorm E ^ (2 ^ k) := infNorm_matPow_le hn E (2 ^ k)
  have hpow : Filter.Tendsto (fun m : ℕ => infNorm E ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (infNorm_nonneg E) hcontract
  have hexponents : Filter.Tendsto (fun k : ℕ => 2 ^ k)
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  exact squeeze_zero_norm' (Filter.Eventually.of_forall hentry)
    (hpow.comp hexponents)

/-- Under an infinity-norm contraction of the initial left residual, every
left-residual entry of the Schulz iterates tends to zero. -/
theorem schulzLeftResidual_tendsto_zero_of_infNorm_lt_one
    {n : ℕ} (hn : 0 < n) (A X0 : Fin n → Fin n → ℝ)
    (hcontract : infNorm (schulzLeftResidual n A X0) < 1)
    (i j : Fin n) :
    Filter.Tendsto
      (fun k => schulzLeftResidual n A
        (schulzIter n A X0 k) i j)
      Filter.atTop (nhds 0) := by
  simpa only [schulzLeftResidual_iter] using
    matPow_twoPow_entry_tendsto_zero_of_infNorm_lt_one hn
      (schulzLeftResidual n A X0) hcontract i j

/-- Exact reconstruction of an iterate from a left inverse and its left
residual: `X_k = A⁻¹ - A⁻¹(I-A X_k)`. -/
theorem schulzIter_eq_inverse_sub_leftResidual
    (n : ℕ) (A A_inv X0 : Fin n → Fin n → ℝ)
    (hInv : IsLeftInverse n A A_inv) (k : ℕ) :
    schulzIter n A X0 k =
      fun i j => A_inv i j -
        matMul n A_inv
          (schulzLeftResidual n A (schulzIter n A X0 k)) i j := by
  have hInvM : Matrix.of A_inv * Matrix.of A =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using hInv i j
  change Matrix.of (schulzIter n A X0 k) =
    Matrix.of (fun i j => A_inv i j -
      matMul n A_inv
        (schulzLeftResidual n A (schulzIter n A X0 k)) i j)
  rw [matrixOf_sub, matrixOf_matMul,
    matrixOf_leftResidual]
  calc
    Matrix.of (schulzIter n A X0 k) =
        (Matrix.of A_inv * Matrix.of A) *
          Matrix.of (schulzIter n A X0 k) := by rw [hInvM, one_mul]
    _ = Matrix.of A_inv - Matrix.of A_inv *
        (1 - Matrix.of A * Matrix.of (schulzIter n A X0 k)) := by
      noncomm_ring

/-- A square Schulz iteration converges entrywise to a certified inverse under
the repository-level sufficient condition `‖I-A X0‖∞ < 1`. -/
theorem schulzIter_tendsto_inverse_of_leftResidual_infNorm_lt_one
    {n : ℕ} (hn : 0 < n) (A A_inv X0 : Fin n → Fin n → ℝ)
    (hInv : IsLeftInverse n A A_inv)
    (hcontract : infNorm (schulzLeftResidual n A X0) < 1)
    (i j : Fin n) :
    Filter.Tendsto (fun k => schulzIter n A X0 k i j)
      Filter.atTop (nhds (A_inv i j)) := by
  have hproduct : Filter.Tendsto
      (fun k => matMul n A_inv
        (schulzLeftResidual n A (schulzIter n A X0 k)) i j)
      Filter.atTop (nhds 0) := by
    simpa [matMul] using
      tendsto_finset_sum (Finset.univ : Finset (Fin n))
        (fun l _ =>
          (schulzLeftResidual_tendsto_zero_of_infNorm_lt_one
            hn A X0 hcontract l j).const_mul (A_inv i l))
  have hlimit := (tendsto_const_nhds.sub hproduct :
    Filter.Tendsto
      (fun k => A_inv i j - matMul n A_inv
        (schulzLeftResidual n A (schulzIter n A X0 k)) i j)
      Filter.atTop (nhds (A_inv i j - 0)))
  rw [show (fun k => schulzIter n A X0 k i j) =
      (fun k => A_inv i j - matMul n A_inv
        (schulzLeftResidual n A (schulzIter n A X0 k)) i j) by
    funext k
    exact congrFun (congrFun
      (schulzIter_eq_inverse_sub_leftResidual n A A_inv X0 hInv k) i) j]
  simpa using hlimit

end NumStability.MatrixInverseAnalysis
