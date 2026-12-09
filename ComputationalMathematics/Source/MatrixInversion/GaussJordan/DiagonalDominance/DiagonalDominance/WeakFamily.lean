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
import ComputationalMathematics.Analysis.FirstOrder.MatrixFamilies.AsymptoticFamilies
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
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
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Accumulation.GaussJordanAccumulation
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanQConstruction
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanStep
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.ForwardError.ForwardError.GJEAsymptoticFamilies

/-!
# DiagonalDominance WeakFamily

Canonical destination for material split out of
`NumStability.Algorithms.Ch14Corollary147WeakFamily` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Filter Asymptotics
open scoped BigOperators Topology
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/-- Entrywise `O(g)` control of a matrix family. -/
def MatrixFamilyIsBigO {ι : Type*} (l : Filter ι) {m n : Nat}
    (M : ι -> Fin m -> Fin n -> Real) (g : ι -> Real) : Prop :=
  forall i j, (fun t => M t i j) =O[l] g

/-- Componentwise `O(g)` control of a vector family. -/
def VectorFamilyIsBigO {ι : Type*} (l : Filter ι) {n : Nat}
    (v : ι -> Fin n -> Real) (g : ι -> Real) : Prop :=
  forall i, (fun t => v t i) =O[l] g

theorem fixedMatrix_isBigOOne {ι : Type*} {l : Filter ι}
    {m n : Nat} (A : Fin m -> Fin n -> Real) :
    MatrixFamilyIsBigOOne l (fun _ : ι => A) := by
  intro i j
  exact Asymptotics.isBigO_const_const (A i j) one_ne_zero l

theorem fixedVector_isBigOOne {ι : Type*} {l : Filter ι}
    {n : Nat} (x : Fin n -> Real) :
    VectorFamilyIsBigOOne l (fun _ : ι => x) := by
  intro i
  exact Asymptotics.isBigO_const_const (x i) one_ne_zero l

theorem matrixFamily_mul_isBigO
    {ι : Type*} {l : Filter ι} {n : Nat}
    {M N : ι -> Fin n -> Fin n -> Real} {f g : ι -> Real}
    (hM : MatrixFamilyIsBigO l M f)
    (hN : MatrixFamilyIsBigO l N g) :
    MatrixFamilyIsBigO l (fun t => matMul n (M t) (N t))
      (fun t => f t * g t) := by
  intro i j
  simpa only [matMul, Finset.sum_fn] using!
    (Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
      (hM i k).mul (hN k j)))

theorem matrixFamily_mul_isBigOOne
    {ι : Type*} {l : Filter ι} {n : Nat}
    {M N : ι -> Fin n -> Fin n -> Real}
    (hM : MatrixFamilyIsBigOOne l M)
    (hN : MatrixFamilyIsBigOOne l N) :
    MatrixFamilyIsBigOOne l (fun t => matMul n (M t) (N t)) := by
  intro i j
  simpa only [matMul, mul_one, Finset.sum_fn] using!
    (Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
      (hM i k).mul (hN k j)))

theorem matrixVectorFamily_mul_isBigO
    {ι : Type*} {l : Filter ι} {n : Nat}
    {M : ι -> Fin n -> Fin n -> Real} {x : ι -> Fin n -> Real}
    {f g : ι -> Real}
    (hM : MatrixFamilyIsBigO l M f)
    (hx : VectorFamilyIsBigO l x g) :
    VectorFamilyIsBigO l (fun t => matMulVec n (M t) (x t))
      (fun t => f t * g t) := by
  intro i
  simpa only [matMulVec, Finset.sum_fn] using!
    (Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
      (hM i k).mul (hx k)))

theorem matrixVectorFamily_mul_isBigOOne
    {ι : Type*} {l : Filter ι} {n : Nat}
    {M : ι -> Fin n -> Fin n -> Real} {x : ι -> Fin n -> Real}
    (hM : MatrixFamilyIsBigOOne l M)
    (hx : VectorFamilyIsBigOOne l x) :
    VectorFamilyIsBigOOne l (fun t => matMulVec n (M t) (x t)) := by
  intro i
  simpa only [matMulVec, mul_one, Finset.sum_fn] using!
    (Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
      (hM i k).mul (hx k)))

theorem matrixFamily_absDifference_isBigO
    {ι : Type*} {l : Filter ι} {m n : Nat}
    {M : ι -> Fin m -> Fin n -> Real} (A : Fin m -> Fin n -> Real)
    {u : ι -> Real}
    (hM : MatrixFamilyIsBigO l (fun t i j => M t i j - A i j) u) :
    MatrixFamilyIsBigO l
      (fun t i j => |M t i j| - |A i j|) u := by
  intro i j
  have hdom : (fun t => |M t i j| - |A i j|) =O[l]
      (fun t => M t i j - A i j) := by
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [] with t
    simpa only [Real.norm_eq_abs] using
      abs_abs_sub_abs_le_abs_sub (M t i j) (A i j)
  exact hdom.trans (hM i j)

theorem matrixFamily_productDifference_isBigO
    {ι : Type*} {l : Filter ι} {n : Nat}
    {M N : ι -> Fin n -> Fin n -> Real}
    (A B : Fin n -> Fin n -> Real) {u : ι -> Real}
    (hMdiff : MatrixFamilyIsBigO l (fun t i j => M t i j - A i j) u)
    (hNdiff : MatrixFamilyIsBigO l (fun t i j => N t i j - B i j) u)
    (hN : MatrixFamilyIsBigOOne l N) :
    MatrixFamilyIsBigO l
      (fun t i j => matMul n (M t) (N t) i j - matMul n A B i j) u := by
  intro i j
  have hsum :
      (fun t => Finset.sum Finset.univ (fun k : Fin n =>
        (M t i k - A i k) * N t k j + A i k * (N t k j - B k j)))
        =O[l] u := by
    apply Asymptotics.IsBigO.fun_sum
    intro k _
    have h1 : (fun t => (M t i k - A i k) * N t k j) =O[l] u := by
      simpa only [mul_one] using (hMdiff i k).mul (hN k j)
    have h2 : (fun t => A i k * (N t k j - B k j)) =O[l] u :=
      (hNdiff k j).const_mul_left (A i k)
    exact h1.add h2
  convert hsum using 1
  funext t
  unfold matMul
  change (∑ k : Fin n, M t i k * N t k j) -
      (∑ k : Fin n, A i k * B k j) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem matrixVectorFamily_actionDifference_isBigO
    {ι : Type*} {l : Filter ι} {n : Nat}
    {M : ι -> Fin n -> Fin n -> Real} (A : Fin n -> Fin n -> Real)
    {x : ι -> Fin n -> Real} {u : ι -> Real}
    (hMdiff : MatrixFamilyIsBigO l (fun t i j => M t i j - A i j) u)
    (hx : VectorFamilyIsBigOOne l x) :
    VectorFamilyIsBigO l
      (fun t i => matMulVec n (M t) (x t) i - matMulVec n A (x t) i) u := by
  intro i
  have hsum :
      (fun t => Finset.sum Finset.univ
        (fun k : Fin n => (M t i k - A i k) * x t k)) =O[l] u := by
    apply Asymptotics.IsBigO.fun_sum
    intro k _
    simpa only [mul_one] using (hMdiff i k).mul (hx k)
  convert hsum using 1
  funext t
  unfold matMulVec
  change (∑ k : Fin n, M t i k * x t k) -
      (∑ k : Fin n, A i k * x t k) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem vectorFamily_infNorm_isBigO
    {ι : Type*} {l : Filter ι} {n : Nat}
    {v : ι -> Fin n -> Real} {g : ι -> Real}
    (hv : VectorFamilyIsBigO l v g) :
    (fun t => infNormVec (v t)) =O[l] g := by
  let total : ι -> Real := fun t => Finset.sum Finset.univ (fun i : Fin n => |v t i|)
  have htotal : total =O[l] g := by
    dsimp [total]
    apply Asymptotics.IsBigO.fun_sum
    intro i _
    simpa only [Real.norm_eq_abs] using (hv i).norm_left
  have hnorm : (fun t => infNormVec (v t)) =O[l] total := by
    apply Asymptotics.IsBigO.of_norm_le
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (infNormVec_nonneg (v t))]
    apply infNormVec_le_of_abs_le
    · intro i
      exact Finset.single_le_sum
        (fun j _ => abs_nonneg (v t j)) (Finset.mem_univ i)
    · exact Finset.sum_nonneg (fun i _ => abs_nonneg (v t i))
  exact hnorm.trans htotal

/-- Simultaneous first-order changes in a matrix and a vector give a
first-order change in their action. The computed vector is assumed locally
bounded; the comparison matrix and vector are fixed. -/
theorem matrixVectorFamily_productDifference_isBigO
    {iota : Type*} {l : Filter iota} {n : Nat}
    {M : iota -> Fin n -> Fin n -> Real} (A : Fin n -> Fin n -> Real)
    {x y : iota -> Fin n -> Real} {u : iota -> Real}
    (hMdiff : MatrixFamilyIsBigO l (fun t i j => M t i j - A i j) u)
    (hxdiff : VectorFamilyIsBigO l (fun t i => x t i - y t i) u)
    (hx : VectorFamilyIsBigOOne l x) :
    VectorFamilyIsBigO l
      (fun t i => matMulVec n (M t) (x t) i - matMulVec n A (y t) i) u := by
  intro i
  have hsum :
      (fun t => Finset.sum Finset.univ (fun k : Fin n =>
        (M t i k - A i k) * x t k + A i k * (x t k - y t k))) =O[l] u := by
    apply Asymptotics.IsBigO.fun_sum
    intro k _
    have h1 : (fun t => (M t i k - A i k) * x t k) =O[l] u := by
      simpa only [mul_one] using (hMdiff i k).mul (hx k)
    have h2 : (fun t => A i k * (x t k - y t k)) =O[l] u :=
      (hxdiff k).const_mul_left (A i k)
    exact h1.add h2
  convert hsum using 1
  funext t
  unfold matMulVec
  change (∑ k : Fin n, M t i k * x t k) -
      (∑ k : Fin n, A i k * y t k) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Matrix multiplication distributes over pointwise subtraction in its left
argument. -/
theorem matrixInverseMatMul_sub_left (n : Nat)
    (A B C : Fin n -> Fin n -> Real) :
    matMul n (fun i j => A i j - B i j) C =
      fun i j => matMul n A C i j - matMul n B C i j := by
  ext i j
  unfold matMul
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Matrix multiplication distributes over pointwise subtraction in its right
argument. -/
theorem matMul_sub_right (n : Nat)
    (A B C : Fin n -> Fin n -> Real) :
    matMul n A (fun i j => B i j - C i j) =
      fun i j => matMul n A B i j - matMul n A C i j := by
  ext i j
  unfold matMul
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Exact inverse perturbation identity
`Uhat_inv - U_inv = -Uhat_inv (Uhat - U) U_inv`.

Only a left-inverse certificate for the computed pair and a right-inverse
certificate for the exact pair are used. -/
theorem inverseDifference_identity (n : Nat)
    (U_hat U U_hat_inv U_inv : Fin n -> Fin n -> Real)
    (hUhat : IsLeftInverse n U_hat U_hat_inv)
    (hU : IsRightInverse n U U_inv) :
    (fun i j => U_hat_inv i j - U_inv i j) =
      (fun i j => -matMul n
        (matMul n U_hat_inv (fun a b => U_hat a b - U a b)) U_inv i j) := by
  have hleft : matMul n U_hat_inv U_hat = idMatrix n := by
    ext i j
    simpa only [matMul, idMatrix] using hUhat i j
  have hright : matMul n U U_inv = idMatrix n := by
    ext i j
    simpa only [matMul, idMatrix] using hU i j
  have hproduct :
      matMul n (matMul n U_hat_inv (fun a b => U_hat a b - U a b)) U_inv =
        (fun i j => U_inv i j - U_hat_inv i j) := by
    calc
      matMul n (matMul n U_hat_inv (fun a b => U_hat a b - U a b)) U_inv =
          matMul n
            (fun i j => matMul n U_hat_inv U_hat i j -
              matMul n U_hat_inv U i j) U_inv := by
            rw [matMul_sub_right]
      _ = fun i j =>
          matMul n (matMul n U_hat_inv U_hat) U_inv i j -
            matMul n (matMul n U_hat_inv U) U_inv i j :=
        matrixInverseMatMul_sub_left n _ _ _
      _ = fun i j =>
          matMul n (matMul n U_hat_inv U_hat) U_inv i j -
            matMul n U_hat_inv (matMul n U U_inv) i j := by
        funext i j
        rw [congrFun (congrFun (matMul_assoc n U_hat_inv U U_inv) i) j]
      _ = fun i j => U_inv i j - U_hat_inv i j := by
        rw [hleft, hright, matMul_id_left, matMul_id_right]
  rw [hproduct]
  funext i j
  ring

/-- A family of successful concrete GJE executions approaching an exact
no-pivot factorization `A = L U`.

The `X_abs` field is the one transparent consistency contract not presently
derived from the full rounded recurrence: it says that the internal absolute
accumulation state approaches the exact inverse product `|U||U^-1|`. It names
an algorithm state, contains no residual or forward-error expression, and is
therefore not target-shaped. Computed inverse proximity is not assumed; it is
derived below from `upper_proximity` and the exact inverse identity. -/
structure GJERowDominantWeakFamily
    (iota : Type*) (l : Filter iota) (n : Nat)
    (A L U U_inv : Fin n -> Fin n -> Real)
    (b : Fin n -> Real) (start : Nat) where
  run : GJEConcreteFamily iota l n A b start
  U_hat_inv : iota -> Fin n -> Fin n -> Real
  z : iota -> Fin n -> Real
  computed_upper_inverse : forall t,
    IsInverse n (run.V t start) (U_hat_inv t)
  exact_lower_proximity : MatrixFamilyIsBigO l
    (fun t i j => run.L_hat t i j - L i j) (fun t => (run.model t).u)
  exact_upper_proximity : MatrixFamilyIsBigO l
    (fun t i j => run.V t start i j - U i j) (fun t => (run.model t).u)
  xabs_consistency : MatrixFamilyIsBigO l
    (fun t i j => gjeConcreteFamilyXabs run t i j -
      matMul n (absMatrix n U) (absMatrix n U_inv) i j)
    (fun t => (run.model t).u)
  U_hat_inv_isBigO_one : MatrixFamilyIsBigOOne l U_hat_inv
  z_isBigO_one : VectorFamilyIsBigOOne l z
  upper_solve : forall t i,
    matMulVec n (run.V t start) (z t) i = run.xseq t start i
  pabs_isBigO_one : MatrixFamilyIsBigOOne l
    (gjeConcreteFamilyPabs run)

/-- The exact inverse identity turns `Uhat-U = O(u)` into
`Uhat^-1-U^-1 = O(u)`. This is why inverse proximity is absent from the family
contract. -/
theorem gjeRowDominantWeak_inverse_proximity_isBigO
    {iota : Type*} {l : Filter iota} {n : Nat}
    {A L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (hUinv : IsInverse n U U_inv) :
    MatrixFamilyIsBigO l
      (fun t i j => F.U_hat_inv t i j - U_inv i j)
      (fun t => (F.run.model t).u) := by
  let unit : iota -> Real := fun t => (F.run.model t).u
  have hfirst : MatrixFamilyIsBigO l
      (fun t => matMul n (F.U_hat_inv t)
        (fun i j => F.run.V t start i j - U i j)) unit := by
    have h := matrixFamily_mul_isBigO
      (M := F.U_hat_inv)
      (N := fun t i j => F.run.V t start i j - U i j)
      (f := fun _ : iota => (1 : Real)) (g := unit)
      F.U_hat_inv_isBigO_one F.exact_upper_proximity
    simpa only [one_mul] using h
  have htriple : MatrixFamilyIsBigO l
      (fun t => matMul n
        (matMul n (F.U_hat_inv t)
          (fun i j => F.run.V t start i j - U i j)) U_inv) unit := by
    have hfixed : MatrixFamilyIsBigO l
        (fun _ : iota => U_inv) (fun _ : iota => (1 : Real)) :=
      fixedMatrix_isBigOOne U_inv
    have h := matrixFamily_mul_isBigO
      (M := fun t => matMul n (F.U_hat_inv t)
        (fun i j => F.run.V t start i j - U i j))
      (N := fun _ : iota => U_inv) (f := unit)
      (g := fun _ : iota => (1 : Real)) hfirst hfixed
    simpa only [mul_one] using h
  intro i j
  have hneg := (htriple i j).neg_left
  convert hneg using 1
  funext t
  exact congrFun (congrFun
    (inverseDifference_identity n (F.run.V t start) U
      (F.U_hat_inv t) U_inv (F.computed_upper_inverse t).1 hUinv.2) i) j

/-- Exact absolute inverse product used in the printed residual object. -/
noncomputable def gjeRowDominantWeakExactX (n : Nat)
    (U U_inv : Fin n -> Fin n -> Real) : Fin n -> Fin n -> Real :=
  matMul n (absMatrix n U) (absMatrix n U_inv)

/-- The concrete residual leading object differs from the exact
row-dominant leading object by `O(u)`. -/
theorem gjeRowDominantWeak_residualLeading_difference_isBigO
    {iota : Type*} {l : Filter iota} {n : Nat}
    {A L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start) :
    VectorFamilyIsBigO l
      (fun t i =>
        gjeResidualS2 n (F.run.L_hat t)
            (gjeConcreteFamilyXabs F.run t) (F.run.V t start)
            (F.run.x_hat t) i -
          gjeResidualS2 n L
            (gjeRowDominantWeakExactX n U U_inv) U (F.run.x_hat t) i)
      (fun t => (F.run.model t).u) := by
  let unit : iota -> Real := fun t => (F.run.model t).u
  have hxabs : VectorFamilyIsBigOOne l
      (fun t i => |F.run.x_hat t i|) :=
    vectorFamily_abs_isBigOOne F.run.x_hat_isBigO_one
  have hUabsOne : MatrixFamilyIsBigOOne l
      (fun t i j => |F.run.V t start i j|) :=
    matrixFamily_abs_isBigOOne F.run.U_hat_isBigO_one
  have hUabsDiff : MatrixFamilyIsBigO l
      (fun t i j => |F.run.V t start i j| - |U i j|) unit :=
    matrixFamily_absDifference_isBigO U F.exact_upper_proximity
  have hUactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n (fun i j => |F.run.V t start i j|)
        (fun i => |F.run.x_hat t i|)) :=
    matrixVectorFamily_mul_isBigOOne hUabsOne hxabs
  have hUactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |F.run.V t start a j|)
            (fun j => |F.run.x_hat t j|) i -
          matMulVec n (absMatrix n U)
            (fun j => |F.run.x_hat t j|) i) unit := by
    exact matrixVectorFamily_actionDifference_isBigO
      (M := fun t i j => |F.run.V t start i j|) (absMatrix n U)
      (by simpa only [absMatrix] using hUabsDiff) hxabs
  have hXabsOne : MatrixFamilyIsBigOOne l
      (fun t i j => |gjeConcreteFamilyXabs F.run t i j|) :=
    matrixFamily_abs_isBigOOne F.run.X_abs_isBigO_one
  have hXabsDiff : MatrixFamilyIsBigO l
      (fun t i j =>
        |gjeConcreteFamilyXabs F.run t i j| -
          |gjeRowDominantWeakExactX n U U_inv i j|) unit :=
    matrixFamily_absDifference_isBigO
      (gjeRowDominantWeakExactX n U U_inv) F.xabs_consistency
  have hXactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n
        (fun i j => |gjeConcreteFamilyXabs F.run t i j|)
        (matMulVec n (fun i j => |F.run.V t start i j|)
          (fun i => |F.run.x_hat t i|))) :=
    matrixVectorFamily_mul_isBigOOne hXabsOne hUactionOne
  have hXactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n
            (fun a j => |gjeConcreteFamilyXabs F.run t a j|)
            (matMulVec n (fun a j => |F.run.V t start a j|)
              (fun j => |F.run.x_hat t j|)) i -
          matMulVec n (absMatrix n (gjeRowDominantWeakExactX n U U_inv))
            (matMulVec n (absMatrix n U)
              (fun j => |F.run.x_hat t j|)) i) unit := by
    exact matrixVectorFamily_productDifference_isBigO
      (M := fun t i j => |gjeConcreteFamilyXabs F.run t i j|)
      (A := absMatrix n (gjeRowDominantWeakExactX n U U_inv))
      (x := fun t => matMulVec n (fun i j => |F.run.V t start i j|)
        (fun i => |F.run.x_hat t i|))
      (y := fun t => matMulVec n (absMatrix n U)
        (fun i => |F.run.x_hat t i|))
      (by simpa only [absMatrix] using hXabsDiff) hUactionDiff hUactionOne
  have hLabsOne : MatrixFamilyIsBigOOne l
      (fun t i j => |F.run.L_hat t i j|) :=
    matrixFamily_abs_isBigOOne F.run.L_hat_isBigO_one
  have hLabsDiff : MatrixFamilyIsBigO l
      (fun t i j => |F.run.L_hat t i j| - |L i j|) unit :=
    matrixFamily_absDifference_isBigO L F.exact_lower_proximity
  have hfinal := matrixVectorFamily_productDifference_isBigO
    (M := fun t i j => |F.run.L_hat t i j|) (A := absMatrix n L)
    (x := fun t => matMulVec n
      (fun i j => |gjeConcreteFamilyXabs F.run t i j|)
      (matMulVec n (fun i j => |F.run.V t start i j|)
        (fun i => |F.run.x_hat t i|)))
    (y := fun t => matMulVec n
      (absMatrix n (gjeRowDominantWeakExactX n U U_inv))
      (matMulVec n (absMatrix n U) (fun i => |F.run.x_hat t i|)))
    (by simpa only [absMatrix] using hLabsDiff) hXactionDiff hXactionOne
  simpa only [gjeResidualS2, absMatrix, absVec] using! hfinal

/-- A fixed matrix preserves a componentwise asymptotic difference between
two vector families. -/
theorem fixedMatrix_vectorDifference_isBigO
    {iota : Type*} {l : Filter iota} {n : Nat}
    (A : Fin n -> Fin n -> Real) {x y : iota -> Fin n -> Real}
    {u : iota -> Real}
    (hxy : VectorFamilyIsBigO l (fun t i => x t i - y t i) u) :
    VectorFamilyIsBigO l
      (fun t i => matMulVec n A (x t) i - matMulVec n A (y t) i) u := by
  intro i
  have hsum :
      (fun t => Finset.sum Finset.univ
        (fun k : Fin n => A i k * (x t k - y t k))) =O[l] u := by
    apply Asymptotics.IsBigO.fun_sum
    intro k _
    exact (hxy k).const_mul_left (A i k)
  convert hsum using 1
  funext t
  unfold matMulVec
  change (∑ k : Fin n, A i k * x t k) -
      (∑ k : Fin n, A i k * y t k) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The first forward leading object `T1` changes by `O(u)`. -/
theorem gjeRowDominantWeak_forwardT1_difference_isBigO
    {iota : Type*} {l : Filter iota} {n : Nat}
    {A A_inv L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start) :
    VectorFamilyIsBigO l
      (fun t i =>
        gjeForwardT1 n A_inv (F.run.L_hat t) (F.run.V t start)
            (F.run.x_hat t) i -
          gjeForwardT1 n A_inv L U (F.run.x_hat t) i)
      (fun t => (F.run.model t).u) := by
  let unit : iota -> Real := fun t => (F.run.model t).u
  have hxabs : VectorFamilyIsBigOOne l
      (fun t i => |F.run.x_hat t i|) :=
    vectorFamily_abs_isBigOOne F.run.x_hat_isBigO_one
  have hUabsOne : MatrixFamilyIsBigOOne l
      (fun t i j => |F.run.V t start i j|) :=
    matrixFamily_abs_isBigOOne F.run.U_hat_isBigO_one
  have hUabsDiff : MatrixFamilyIsBigO l
      (fun t i j => |F.run.V t start i j| - |U i j|) unit :=
    matrixFamily_absDifference_isBigO U F.exact_upper_proximity
  have hUactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n (fun i j => |F.run.V t start i j|)
        (fun i => |F.run.x_hat t i|)) :=
    matrixVectorFamily_mul_isBigOOne hUabsOne hxabs
  have hUactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |F.run.V t start a j|)
            (fun j => |F.run.x_hat t j|) i -
          matMulVec n (absMatrix n U)
            (fun j => |F.run.x_hat t j|) i) unit :=
    matrixVectorFamily_actionDifference_isBigO
      (M := fun t i j => |F.run.V t start i j|) (absMatrix n U)
      (by simpa only [absMatrix] using hUabsDiff) hxabs
  have hLabsOne : MatrixFamilyIsBigOOne l
      (fun t i j => |F.run.L_hat t i j|) :=
    matrixFamily_abs_isBigOOne F.run.L_hat_isBigO_one
  have hLabsDiff : MatrixFamilyIsBigO l
      (fun t i j => |F.run.L_hat t i j| - |L i j|) unit :=
    matrixFamily_absDifference_isBigO L F.exact_lower_proximity
  have hLactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n (fun i j => |F.run.L_hat t i j|)
        (matMulVec n (fun i j => |F.run.V t start i j|)
          (fun i => |F.run.x_hat t i|))) :=
    matrixVectorFamily_mul_isBigOOne hLabsOne hUactionOne
  have hLactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |F.run.L_hat t a j|)
            (matMulVec n (fun a j => |F.run.V t start a j|)
              (fun j => |F.run.x_hat t j|)) i -
          matMulVec n (absMatrix n L)
            (matMulVec n (absMatrix n U)
              (fun j => |F.run.x_hat t j|)) i) unit :=
    matrixVectorFamily_productDifference_isBigO
      (M := fun t i j => |F.run.L_hat t i j|) (A := absMatrix n L)
      (x := fun t => matMulVec n (fun i j => |F.run.V t start i j|)
        (fun i => |F.run.x_hat t i|))
      (y := fun t => matMulVec n (absMatrix n U)
        (fun i => |F.run.x_hat t i|))
      (by simpa only [absMatrix] using hLabsDiff) hUactionDiff hUactionOne
  have hfinal := fixedMatrix_vectorDifference_isBigO
    (absMatrix n A_inv) hLactionDiff
  simpa only [gjeForwardT1, absMatrix, absVec] using! hfinal

/-- The inverse-based forward leading object `T2` changes by `O(u)`. -/
theorem gjeRowDominantWeak_forwardT2_difference_isBigO
    {iota : Type*} {l : Filter iota} {n : Nat}
    {A L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (hUinv : IsInverse n U U_inv) :
    VectorFamilyIsBigO l
      (fun t i =>
        gjeForwardT2 n (absMatrix n (F.U_hat_inv t))
            (F.run.V t start) (F.run.x_hat t) i -
          gjeForwardT2 n (absMatrix n U_inv) U
            (F.run.x_hat t) i)
      (fun t => (F.run.model t).u) := by
  let unit : iota -> Real := fun t => (F.run.model t).u
  have hxabs : VectorFamilyIsBigOOne l
      (fun t i => |F.run.x_hat t i|) :=
    vectorFamily_abs_isBigOOne F.run.x_hat_isBigO_one
  have hUabsOne : MatrixFamilyIsBigOOne l
      (fun t i j => |F.run.V t start i j|) :=
    matrixFamily_abs_isBigOOne F.run.U_hat_isBigO_one
  have hUabsDiff : MatrixFamilyIsBigO l
      (fun t i j => |F.run.V t start i j| - |U i j|) unit :=
    matrixFamily_absDifference_isBigO U F.exact_upper_proximity
  have hUactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n (fun i j => |F.run.V t start i j|)
        (fun i => |F.run.x_hat t i|)) :=
    matrixVectorFamily_mul_isBigOOne hUabsOne hxabs
  have hUactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |F.run.V t start a j|)
            (fun j => |F.run.x_hat t j|) i -
          matMulVec n (absMatrix n U)
            (fun j => |F.run.x_hat t j|) i) unit :=
    matrixVectorFamily_actionDifference_isBigO
      (M := fun t i j => |F.run.V t start i j|) (absMatrix n U)
      (by simpa only [absMatrix] using hUabsDiff) hxabs
  have hInvDiff := gjeRowDominantWeak_inverse_proximity_isBigO F hUinv
  have hInvAbsDiff : MatrixFamilyIsBigO l
      (fun t i j => |F.U_hat_inv t i j| - |U_inv i j|) unit :=
    matrixFamily_absDifference_isBigO U_inv hInvDiff
  have hInvAbsOne : MatrixFamilyIsBigOOne l
      (fun t i j => |F.U_hat_inv t i j|) :=
    matrixFamily_abs_isBigOOne F.U_hat_inv_isBigO_one
  have hfinal := matrixVectorFamily_productDifference_isBigO
    (M := fun t i j => |F.U_hat_inv t i j|) (A := absMatrix n U_inv)
    (x := fun t => matMulVec n (fun i j => |F.run.V t start i j|)
      (fun i => |F.run.x_hat t i|))
    (y := fun t => matMulVec n (absMatrix n U)
      (fun i => |F.run.x_hat t i|))
    (by simpa only [absMatrix] using hInvAbsDiff) hUactionDiff hUactionOne
  simpa only [gjeForwardT2, absMatrix, absVec] using! hfinal

/-- The combined forward core `T1 + 3*T2` changes by `O(u)`. -/
theorem gjeRowDominantWeak_forwardCore_difference_isBigO
    {iota : Type*} {l : Filter iota} {n : Nat}
    {A A_inv L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (hUinv : IsInverse n U U_inv) :
    VectorFamilyIsBigO l
      (fun t i =>
        (gjeForwardT1 n A_inv (F.run.L_hat t) (F.run.V t start)
            (F.run.x_hat t) i +
          3 * gjeForwardT2 n (absMatrix n (F.U_hat_inv t))
            (F.run.V t start) (F.run.x_hat t) i) -
        (gjeForwardT1 n A_inv L U (F.run.x_hat t) i +
          3 * gjeForwardT2 n (absMatrix n U_inv) U
            (F.run.x_hat t) i))
      (fun t => (F.run.model t).u) := by
  intro i
  have h1 := gjeRowDominantWeak_forwardT1_difference_isBigO
    (A_inv := A_inv) F i
  have h2 := gjeRowDominantWeak_forwardT2_difference_isBigO F hUinv i
  have h := h1.add (h2.const_mul_left (3 : Real))
  convert h using 1
  funext t
  ring

/-- Exact residual correction after replacing the computed leading object by
the exact row-dominant one. The second summand is the full explicit
higher-order expression. -/
noncomputable def gjeRowDominantWeakResidualRemainder
    {iota : Type*} {l : Filter iota} (n : Nat)
    {A L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (t : iota) (i : Fin n) : Real :=
  8 * (n : Real) * (F.run.model t).u *
      (gjeResidualS2 n (F.run.L_hat t)
          (gjeConcreteFamilyXabs F.run t) (F.run.V t start)
          (F.run.x_hat t) i -
        gjeResidualS2 n L
          (gjeRowDominantWeakExactX n U U_inv) U (F.run.x_hat t) i) +
    gjeResidualHigherOrder n (F.run.model t) (F.run.L_hat t)
      (gjeConcreteFamilyXabs F.run t) (F.run.V t start)
      (F.run.xseq t start) (F.run.x_hat t) i

/-- Exact vector correction after replacing both computed first-order forward
objects by the corresponding objects formed from the exact factors. -/
noncomputable def gjeRowDominantWeakForwardVectorRemainder
    {iota : Type*} {l : Filter iota} (n : Nat)
    {A L U U_inv : Fin n -> Fin n -> Real}
    (A_inv : Fin n -> Fin n -> Real) {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (t : iota) (i : Fin n) : Real :=
  (2 * (n : Real) * (F.run.model t).u *
        gjeForwardT1 n A_inv (F.run.L_hat t) (F.run.V t start)
          (F.run.x_hat t) i +
      6 * (n : Real) * (F.run.model t).u *
        gjeForwardT2 n (absMatrix n (F.U_hat_inv t))
          (F.run.V t start) (F.run.x_hat t) i) -
    (2 * (n : Real) * (F.run.model t).u *
        gjeForwardT1 n A_inv L U (F.run.x_hat t) i +
      6 * (n : Real) * (F.run.model t).u *
        gjeForwardT2 n (absMatrix n U_inv) U
          (F.run.x_hat t) i) +
    gjeForwardLiteralHigherOrder n (F.run.model t) A_inv
      (F.run.L_hat t) (F.run.V t start)
      (gjeConcreteFamilyPabs F.run t) (F.U_hat_inv t)
      (F.z t) (F.run.xseq t start) (F.run.x_hat t) i

/-- Relative infinity-norm form of the explicit forward remainder. -/
noncomputable def gjeRowDominantWeakForwardRelativeRemainder
    {iota : Type*} {l : Filter iota} (n : Nat)
    {A L U U_inv : Fin n -> Fin n -> Real}
    (A_inv : Fin n -> Fin n -> Real) {b : Fin n -> Real} {start : Nat}
    (x : Fin n -> Real)
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (t : iota) : Real :=
  infNormVec (fun i =>
    gjeRowDominantWeakForwardVectorRemainder n A_inv F t i) / infNormVec x

/-- Triangle inequality in the precise orientation needed to replace
`||x_hat|| / ||x||` by `1 + ||x-x_hat|| / ||x||`. -/
theorem infNormVec_approx_le_exact_add_error {n : Nat}
    (x x_hat : Fin n -> Real) :
    infNormVec x_hat <=
      infNormVec x + infNormVec (fun i => x i - x_hat i) := by
  apply infNormVec_le_of_abs_le
  · intro i
    calc
      |x_hat i| = |x i - (x i - x_hat i)| :=
        congrArg abs (sub_sub_cancel (x i) (x_hat i)).symm
      _ <= |x i| + |x i - x_hat i| := abs_sub _ _
      _ <= infNormVec x + infNormVec (fun j => x j - x_hat j) :=
        add_le_add (abs_le_infNormVec x i)
          (abs_le_infNormVec (fun j => x j - x_hat j) i)
  · exact add_nonneg (infNormVec_nonneg x)
      (infNormVec_nonneg (fun i => x i - x_hat i))

/-- The first-order forward coefficient in. -/
noncomputable def gjeRowDominantWeakForwardLeadingCoefficient
    {iota : Type*} {l : Filter iota} (n : Nat)
    (A A_inv : Fin n -> Fin n -> Real) {L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (t : iota) : Real :=
  4 * (n : Real) ^ 3 * (F.run.model t).u *
    (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.run.dimension_pos)
      A A_inv + 3)

theorem gjeRowDominantWeakForwardLeadingCoefficient_tendsto_zero
    {iota : Type*} {l : Filter iota} (n : Nat)
    (A A_inv : Fin n -> Fin n -> Real) {L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start) :
    Tendsto (gjeRowDominantWeakForwardLeadingCoefficient n A A_inv F) l
      (𝓝 0) := by
  let K : Real := 4 * (n : Real) ^ 3 *
    (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.run.dimension_pos)
      A A_inv + 3)
  have h := F.run.unit_tendsto_zero.const_mul K
  convert h using 1
  · funext t
    dsimp [gjeRowDominantWeakForwardLeadingCoefficient, K]
    ring
  · simp

theorem gjeRowDominantWeakForwardLeadingCoefficient_nonneg
    {iota : Type*} {l : Filter iota} (n : Nat)
    (A A_inv : Fin n -> Fin n -> Real) {L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat}
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (t : iota) :
    0 <= gjeRowDominantWeakForwardLeadingCoefficient n A A_inv F t := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one F.run.dimension_pos
  have hk := kappaInf_nonneg n hn A A_inv
  have hu := (F.run.model t).u_nonneg
  unfold gjeRowDominantWeakForwardLeadingCoefficient
  positivity

/-- The exact correction that removes the computed-solution norm ratio.

Writing `C` for the printed coefficient and `rho` for the already established
relative remainder, solving `e <= C(1+e)+rho` gives
`e <= C + C^2/(1-C) + rho/(1-C)`. -/
noncomputable def gjeRowDominantWeakForwardPrintedRemainder
    {iota : Type*} {l : Filter iota} (n : Nat)
    (A A_inv : Fin n -> Fin n -> Real) {L U U_inv : Fin n -> Fin n -> Real}
    {b : Fin n -> Real} {start : Nat} (x : Fin n -> Real)
    (F : GJERowDominantWeakFamily iota l n A L U U_inv b start)
    (t : iota) : Real :=
  let C := gjeRowDominantWeakForwardLeadingCoefficient n A A_inv F t
  C ^ 2 / (1 - C) +
    gjeRowDominantWeakForwardRelativeRemainder n A_inv x F t / (1 - C)

end MatrixInverseAnalysis
end NumStability
