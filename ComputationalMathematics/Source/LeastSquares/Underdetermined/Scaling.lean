import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Solvers.Executor.Core

/-!
# Row-scaling invariance

Row-scaling invariance of the condition measure in

-/

namespace NumStability

/-- Left row scaling by a diagonal with entries `d`. -/
def underdeterminedRowScale {m n : Nat} (d : Fin m -> Real)
    (A : Fin m -> Fin n -> Real) : Fin m -> Fin n -> Real :=
  fun i j => d i * A i j

/-- Pseudoinverse transformation paired with `underdeterminedRowScale` for a
    nonsingular diagonal row scaling. -/
noncomputable def RowScaledAplus {m n : Nat} (d : Fin m -> Real)
    (Aplus : Fin n -> Fin m -> Real) : Fin n -> Fin m -> Real :=
  fun j i => Aplus j i / d i

/-- Diagonal row scaling and inverse column scaling leave the domain
    projection `Aplus * A` unchanged. -/
theorem rowScaled_domain_projection
    {m n : Nat} (d : Fin m -> Real)
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (hd : forall i, d i ≠ 0) :
    rectMatMul (RowScaledAplus d Aplus) (underdeterminedRowScale d A) =
      rectMatMul Aplus A := by
  ext j k
  unfold rectMatMul RowScaledAplus underdeterminedRowScale
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hd i]

/-- A right inverse remains a right inverse after a nonsingular diagonal row
    scaling and the corresponding inverse scaling of the pseudoinverse. -/
theorem rowScaled_right_inverse
    {m n : Nat} (d : Fin m -> Real)
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (hd : forall i, d i ≠ 0)
    (hRight : rectMatMul A Aplus = idMatrix m) :
    rectMatMul (underdeterminedRowScale d A) (RowScaledAplus d Aplus) =
      idMatrix m := by
  ext i r
  have hentry :
      (Finset.univ.sum fun j : Fin n => A i j * Aplus j r) =
        idMatrix m i r := by
    simpa only [rectMatMul] using congrFun (congrFun hRight i) r
  unfold rectMatMul underdeterminedRowScale RowScaledAplus
  calc
    (Finset.univ.sum fun j : Fin n =>
        d i * A i j * (Aplus j r / d r)) =
        (d i / d r) *
          Finset.univ.sum (fun j : Fin n => A i j * Aplus j r) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          field_simp [hd r]
    _ = (d i / d r) * idMatrix m i r := by rw [hentry]
    _ = idMatrix m i r := by
      by_cases hir : i = r
      · subst r
        simp [idMatrix, hd i]
      · simp [idMatrix, hir]

/-- The transformed table is the Moore--Penrose pseudoinverse of the
    row-scaled matrix whenever the original full-row-rank table has the usual
    right-inverse and symmetric-domain-projection certificates. -/
theorem rowScaled_moorePenrose
    {m n : Nat} (d : Fin m -> Real)
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (hd : forall i, d i ≠ 0)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hDomain : IsSymmetricFiniteMatrix (rectMatMul Aplus A)) :
    RectMoorePenrosePseudoinverse m n
      (underdeterminedRowScale d A) (RowScaledAplus d Aplus) := by
  apply rectMoorePenrosePseudoinverse_of_right_inverse_and_domain_symmetric
  · exact rowScaled_right_inverse d A Aplus hd hRight
  · rw [rowScaled_domain_projection d A Aplus hd]
    exact hDomain

/-- precise prose following the
    display: the row-scaled condition measure
    `cond2(A) = || |Aplus| |A| ||_2` is invariant under nonsingular diagonal
    row scaling, with the correspondingly transformed pseudoinverse. -/
theorem Cond2With_row_scaling
    {m n : Nat} (d : Fin m -> Real)
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (hd : forall i, d i ≠ 0) :
    underdeterminedCond2With (underdeterminedRowScale d A)
        (RowScaledAplus d Aplus) =
      underdeterminedCond2With A Aplus := by
  unfold underdeterminedCond2With
  congr 1
  apply congrArg realRectToCMatrix
  ext j k
  unfold rectMatMul absMatrixRect underdeterminedRowScale RowScaledAplus
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_div, abs_mul]
  field_simp [abs_ne_zero.mpr (hd i)]

end NumStability
