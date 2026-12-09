import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Pseudoinverse.CompactSVD
import ComputationalMathematics.Analysis.SingularValues.CompactSVD
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Solvers.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Specifications.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.SeminormalForm.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.BackwardError.Symmetrization.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.ComponentwiseSensitivity.ComponentwisePerturbation.UnderdeterminedSpec
import ComputationalMathematics.Analysis.MatrixAlgebra

namespace NumStability

open scoped BigOperators

/-!
# Uniqueness


-/

private theorem symmetric_eq_of_mul_eq_left
    {n : Nat} (P Q : Fin n -> Fin n -> Real)
    (hP : IsSymmetricFiniteMatrix P) (hQ : IsSymmetricFiniteMatrix Q)
    (hPQ : rectMatMul P Q = P) (hQP : rectMatMul Q P = Q) :
    P = Q := by
  ext i j
  calc
    P i j = rectMatMul P Q i j := by rw [hPQ]
    _ = rectMatMul Q P j i := by
      unfold rectMatMul
      apply Finset.sum_congr rfl
      intro k _
      rw [hP i k, hQ k j]
      ring
    _ = Q j i := by rw [hQP]
    _ = Q i j := hQ j i
private theorem symmetric_eq_of_mul_eq_right
    {n : Nat} (P Q : Fin n -> Fin n -> Real)
    (hP : IsSymmetricFiniteMatrix P) (hQ : IsSymmetricFiniteMatrix Q)
    (hPQ : rectMatMul P Q = Q) (hQP : rectMatMul Q P = P) :
    P = Q := by
  ext i j
  calc
    P i j = rectMatMul Q P i j := by rw [hQP]
    _ = rectMatMul P Q j i := by
      unfold rectMatMul
      apply Finset.sum_congr rfl
      intro k _
      rw [hQ i k, hP k j]
      ring
    _ = Q j i := by rw [hPQ]
    _ = Q i j := hQ j i
/-- The four Moore--Penrose equations determine the pseudoinverse uniquely.
This is the uniqueness assertion in the. -/
theorem moorePenrose_unique
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (X Y : Fin n -> Fin m -> Real)
    (hX : RectMoorePenrosePseudoinverse m n A X)
    (hY : RectMoorePenrosePseudoinverse m n A Y) :
    X = Y := by
  have hDomainXY :
      rectMatMul (rectMatMul X A) (rectMatMul Y A) = rectMatMul X A := by
    calc
      rectMatMul (rectMatMul X A) (rectMatMul Y A) =
          rectMatMul X (rectMatMul (rectMatMul A Y) A) := by
            rw [rectMatMul_assoc X A (rectMatMul Y A),
              ← rectMatMul_assoc A Y A]
      _ = rectMatMul X A := by rw [hY.reproduces_matrix]
  have hDomainYX :
      rectMatMul (rectMatMul Y A) (rectMatMul X A) = rectMatMul Y A := by
    calc
      rectMatMul (rectMatMul Y A) (rectMatMul X A) =
          rectMatMul Y (rectMatMul (rectMatMul A X) A) := by
            rw [rectMatMul_assoc Y A (rectMatMul X A),
              ← rectMatMul_assoc A X A]
      _ = rectMatMul Y A := by rw [hX.reproduces_matrix]
  have hDomain : rectMatMul X A = rectMatMul Y A :=
    symmetric_eq_of_mul_eq_left
      (rectMatMul X A) (rectMatMul Y A)
      hX.domain_projection_symmetric hY.domain_projection_symmetric
      hDomainXY hDomainYX
  have hRangeXY :
      rectMatMul (rectMatMul A X) (rectMatMul A Y) = rectMatMul A Y := by
    calc
      rectMatMul (rectMatMul A X) (rectMatMul A Y) =
          rectMatMul (rectMatMul (rectMatMul A X) A) Y := by
            exact (rectMatMul_assoc (rectMatMul A X) A Y).symm
      _ = rectMatMul A Y := by rw [hX.reproduces_matrix]
  have hRangeYX :
      rectMatMul (rectMatMul A Y) (rectMatMul A X) = rectMatMul A X := by
    calc
      rectMatMul (rectMatMul A Y) (rectMatMul A X) =
          rectMatMul (rectMatMul (rectMatMul A Y) A) X := by
            exact (rectMatMul_assoc (rectMatMul A Y) A X).symm
      _ = rectMatMul A X := by rw [hY.reproduces_matrix]
  have hRange : rectMatMul A X = rectMatMul A Y :=
    symmetric_eq_of_mul_eq_right
      (rectMatMul A X) (rectMatMul A Y)
      hX.range_projection_symmetric hY.range_projection_symmetric
      hRangeXY hRangeYX
  calc
    X = rectMatMul (rectMatMul X A) X := hX.reproduces_pseudoinverse.symm
    _ = rectMatMul (rectMatMul Y A) X := by rw [hDomain]
    _ = rectMatMul Y (rectMatMul A X) := rectMatMul_assoc Y A X
    _ = rectMatMul Y (rectMatMul A Y) := by rw [hRange]
    _ = rectMatMul (rectMatMul Y A) Y := (rectMatMul_assoc Y A Y).symm
    _ = Y := hY.reproduces_pseudoinverse
/-- Swapping a matrix and its Moore--Penrose inverse swaps the first two
Penrose equations and the two symmetric projections. -/
theorem RectMoorePenrosePseudoinverse.reverse
    {m n : Nat} {A : Fin m -> Fin n -> Real}
    {Aplus : Fin n -> Fin m -> Real}
    (hMP : RectMoorePenrosePseudoinverse m n A Aplus) :
    RectMoorePenrosePseudoinverse n m Aplus A where
  reproduces_matrix := hMP.reproduces_pseudoinverse
  reproduces_pseudoinverse := hMP.reproduces_matrix
  range_projection_symmetric := hMP.domain_projection_symmetric
  domain_projection_symmetric := hMP.range_projection_symmetric
/-- the Moore--Penrose inverse is
involutive.  If `Aplus` is the Moore--Penrose inverse of `A`, then every
Moore--Penrose inverse `Aplusplus` of `Aplus` is exactly `A`. -/
theorem moorePenrose_involutive
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real)
    (Aplusplus : Fin m -> Fin n -> Real)
    (hAplus : RectMoorePenrosePseudoinverse m n A Aplus)
    (hAplusplus : RectMoorePenrosePseudoinverse n m Aplus Aplusplus) :
    Aplusplus = A :=
  moorePenrose_unique Aplus Aplusplus A
    hAplusplus hAplus.reverse
/--  combined source endpoint: the compact-SVD reciprocal table is
the unique Moore--Penrose inverse, and taking its Moore--Penrose inverse again
returns the original arbitrary-rank matrix. -/
theorem compactSVD_unique_and_involutive
    {m n r : Nat} (A : Fin m -> Fin n -> Real)
    (U : Fin m -> Fin r -> Real) (sigma : Fin r -> Real)
    (V : Fin n -> Fin r -> Real)
    (hSVD : CompactRealSVD A U sigma V) :
    let Aplus := sVDPseudoinverse U sigma V
    RectMoorePenrosePseudoinverse m n A Aplus /\
      (forall Y : Fin n -> Fin m -> Real,
        RectMoorePenrosePseudoinverse m n A Y -> Y = Aplus) /\
      (forall Aplusplus : Fin m -> Fin n -> Real,
        RectMoorePenrosePseudoinverse n m Aplus Aplusplus ->
          Aplusplus = A) := by
  dsimp only
  have hMP := compactSVD_moorePenrose A U sigma V hSVD
  refine ⟨hMP, ?_, ?_⟩
  · intro Y hY
    exact moorePenrose_unique A Y _ hY hMP
  · intro Aplusplus hAplusplus
    exact moorePenrose_involutive
      A _ Aplusplus hMP hAplusplus

end NumStability
