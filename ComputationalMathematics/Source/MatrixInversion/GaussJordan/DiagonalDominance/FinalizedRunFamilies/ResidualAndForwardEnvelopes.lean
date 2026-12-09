import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Analysis.FirstOrder.MatrixFamilies.AsymptoticFamilies
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.PerturbationTheory
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.TriangularSolves.Comparison.RowDominance.CorrectedCondition.RowDominance
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Execution.GJEFinalDivisionClosure
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.FinalDivisionStage.FinalizedErrorFamilies
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Pivoting.GaussJordanPivoting
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanQConstruction
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.DiagonalDominance.DiagonalDominance.Closure
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.DiagonalDominance.DiagonalDominance.Concrete
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.DiagonalDominance.DiagonalDominance.FinalDivisionFamilyClosure
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.DiagonalDominance.DiagonalDominance.WeakFamily
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.DiagonalDominance.PrintedTraceFamilies.ResidualAndForwardEndpoints
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.ForwardError.ForwardError.GJEAsymptoticFamilies

/-!
# ResidualAndForwardEnvelopes

Canonical destination for the. declarations relocated from the
historical path `NumStability.Algorithms.Ch14GJERowDominantFinalDivisionFamilyClosure` during wave R08.
Holds 20 declaration(s): 20 public.

Declaration names, kinds, signatures and visibilities are unchanged; the
authored-private declarations keep their names and change only their
mangled module owner, per the reviewed R08 private-normalization map.
-/

open Filter Asymptotics
open scoped BigOperators Topology
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/-- The operational LU backward certificate implies `O(u)` proximity to the
fixed exact no-pivot factors.  This is the perturbative bridge that prevents
the literal final-division endpoint from silently restricting to zero
first-stage factorization error. -/
theorem gjeRowDominantFinalized_factorProximity_isBigO
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    MatrixFamilyIsBigO l
        (fun t i j => F.gje.L_hat t i j - F.L i j)
        (fun t => (F.gje.model t).u) /\
      MatrixFamilyIsBigO l
        (fun t i j => (F.gje.initial t).matrix i j - F.U i j)
        (fun t => (F.gje.model t).u) := by
  apply luBackward_factorProximity_isBigO F.gje.model A F.L F.U
    F.gje.L_hat (fun t => (F.gje.initial t).matrix)
    F.gje.unit_tendsto_zero F.gje.lu_certificate F.gje.valid_n
    F.gje.L_hat_isBigO_one F.gje.U_hat_isBigO_one F.exact_lu
  exact F.exact_lu.det_ne_zero_iff_U_diag_ne_zero.mp F.determinant_ne_zero

/-- The computed upper inverse is also `O(u)` close to the fixed exact upper
inverse, by the exact inverse-difference identity. -/
theorem gjeRowDominantFinalized_inverseProximity_isBigO
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    MatrixFamilyIsBigO l
      (fun t i j => F.gje.U_inv t i j - F.U_inv i j)
      (fun t => (F.gje.model t).u) := by
  let unit : I -> Real := fun t => (F.gje.model t).u
  have hUprox := (gjeRowDominantFinalized_factorProximity_isBigO F).2
  have hfirst : MatrixFamilyIsBigO l
      (fun t => matMul n (F.gje.U_inv t)
        (fun i j => (F.gje.initial t).matrix i j - F.U i j)) unit := by
    have h := matrixFamily_mul_isBigO
      (M := F.gje.U_inv)
      (N := fun t i j => (F.gje.initial t).matrix i j - F.U i j)
      (f := fun _ : I => (1 : Real)) (g := unit)
      F.gje.U_inv_isBigO_one hUprox
    simpa only [one_mul] using h
  have htriple : MatrixFamilyIsBigO l
      (fun t => matMul n
        (matMul n (F.gje.U_inv t)
          (fun i j => (F.gje.initial t).matrix i j - F.U i j)) F.U_inv)
      unit := by
    have hfixed : MatrixFamilyIsBigO l
        (fun _ : I => F.U_inv) (fun _ : I => (1 : Real)) :=
      fixedMatrix_isBigOOne F.U_inv
    have h := matrixFamily_mul_isBigO
      (M := fun t => matMul n (F.gje.U_inv t)
        (fun i j => (F.gje.initial t).matrix i j - F.U i j))
      (N := fun _ : I => F.U_inv) (f := unit)
      (g := fun _ : I => (1 : Real)) hfirst hfixed
    simpa only [mul_one] using h
  intro i j
  have hneg := (htriple i j).neg_left
  convert hneg using 1
  funext t
  exact congrFun (congrFun
    (inverseDifference_identity n (F.gje.initial t).matrix F.U
      (F.gje.U_inv t) F.U_inv (F.gje.computed_upper_inverse t).1
      F.exact_upper_inverse.2) i) j

/-- The computed printed inverse product is `O(u)` close to the exact one. -/
theorem gjeRowDominantFinalized_printedX_difference_isBigO
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    MatrixFamilyIsBigO l
      (fun t i j => gjeRowDominantFinalizedPrintedX F t i j -
        gjeRowDominantWeakExactX n F.U F.U_inv i j)
      (fun t => (F.gje.model t).u) := by
  have hprox := gjeRowDominantFinalized_factorProximity_isBigO F
  have hInv := gjeRowDominantFinalized_inverseProximity_isBigO F
  have hUabs := matrixFamily_absDifference_isBigO F.U hprox.2
  have hInvabs := matrixFamily_absDifference_isBigO F.U_inv hInv
  have h := matrixFamily_productDifference_isBigO
    (M := fun t i j => |(F.gje.initial t).matrix i j|)
    (N := fun t i j => |F.gje.U_inv t i j|)
    (absMatrix n F.U) (absMatrix n F.U_inv)
    (by simpa only [absMatrix] using hUabs)
    (by simpa only [absMatrix] using hInvabs)
    (matrixFamily_abs_isBigOOne F.gje.U_inv_isBigO_one)
  simpa only [gjeRowDominantFinalizedPrintedX,
    gjeRowDominantWeakExactX, absMatrix] using! h

/-- The residual leading object formed with the computed factors and inverse
is `O(u)` close to the exact row-dominant leading object. -/
theorem gjeRowDominantFinalized_printedResidualLeading_difference_isBigO
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    VectorFamilyIsBigO l
      (fun t i =>
        gjeResidualS2 n (F.gje.L_hat t)
            (gjeRowDominantFinalizedPrintedX F t)
            (F.gje.initial t).matrix
            (gjeFinalizedFamilyOutput F.gje t) i -
          gjeResidualS2 n F.L
            (gjeRowDominantWeakExactX n F.U F.U_inv) F.U
            (gjeFinalizedFamilyOutput F.gje t) i)
      (fun t => (F.gje.model t).u) := by
  let unit : I -> Real := fun t => (F.gje.model t).u
  have hprox := gjeRowDominantFinalized_factorProximity_isBigO F
  have hPXdiff := gjeRowDominantFinalized_printedX_difference_isBigO F
  have hxabs := vectorFamily_abs_isBigOOne F.gje.output_isBigO_one
  have hUabsOne := matrixFamily_abs_isBigOOne F.gje.U_hat_isBigO_one
  have hUabsDiff := matrixFamily_absDifference_isBigO F.U hprox.2
  have hUactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|)) :=
    matrixVectorFamily_mul_isBigOOne hUabsOne hxabs
  have hUactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |(F.gje.initial t).matrix a j|)
            (fun j => |gjeFinalizedFamilyOutput F.gje t j|) i -
          matMulVec n (absMatrix n F.U)
            (fun j => |gjeFinalizedFamilyOutput F.gje t j|) i) unit :=
    matrixVectorFamily_actionDifference_isBigO
      (M := fun t i j => |(F.gje.initial t).matrix i j|) (absMatrix n F.U)
      (by simpa only [absMatrix] using hUabsDiff) hxabs
  have hPXOne : MatrixFamilyIsBigOOne l
      (gjeRowDominantFinalizedPrintedX F) :=
    matrixFamily_mul_family_isBigOOne
      (matrixFamily_abs_isBigOOne F.gje.U_hat_isBigO_one)
      (matrixFamily_abs_isBigOOne F.gje.U_inv_isBigO_one)
  have hPXabsDiff := matrixFamily_absDifference_isBigO
    (gjeRowDominantWeakExactX n F.U F.U_inv) hPXdiff
  have hPXactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n
        (fun i j => |gjeRowDominantFinalizedPrintedX F t i j|)
        (matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
          (fun i => |gjeFinalizedFamilyOutput F.gje t i|))) :=
    matrixVectorFamily_mul_isBigOOne
      (matrixFamily_abs_isBigOOne hPXOne) hUactionOne
  have hPXactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |gjeRowDominantFinalizedPrintedX F t a j|)
            (matMulVec n (fun a j => |(F.gje.initial t).matrix a j|)
              (fun j => |gjeFinalizedFamilyOutput F.gje t j|)) i -
          matMulVec n
            (absMatrix n (gjeRowDominantWeakExactX n F.U F.U_inv))
            (matMulVec n (absMatrix n F.U)
              (fun j => |gjeFinalizedFamilyOutput F.gje t j|)) i) unit :=
    matrixVectorFamily_productDifference_isBigO
      (M := fun t i j => |gjeRowDominantFinalizedPrintedX F t i j|)
      (A := absMatrix n (gjeRowDominantWeakExactX n F.U F.U_inv))
      (x := fun t => matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|))
      (y := fun t => matMulVec n (absMatrix n F.U)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|))
      (by simpa only [absMatrix] using hPXabsDiff) hUactionDiff hUactionOne
  have hLabsDiff := matrixFamily_absDifference_isBigO F.L hprox.1
  have hfinal := matrixVectorFamily_productDifference_isBigO
    (M := fun t i j => |F.gje.L_hat t i j|) (A := absMatrix n F.L)
    (x := fun t => matMulVec n
      (fun i j => |gjeRowDominantFinalizedPrintedX F t i j|)
      (matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|)))
    (y := fun t => matMulVec n
      (absMatrix n (gjeRowDominantWeakExactX n F.U F.U_inv))
      (matMulVec n (absMatrix n F.U)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|)))
    (by simpa only [absMatrix] using hLabsDiff) hPXactionDiff hPXactionOne
  simpa only [gjeResidualS2, absMatrix, absVec] using! hfinal

theorem gjeRowDominantFinalizedResidualLeadingCorrection_family_isBigO_u
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) (i : Fin n) :
    (fun t => gjeRowDominantFinalizedResidualLeadingCorrection F t i)
      =O[l] (fun t => (F.gje.model t).u) := by
  simpa only [gjeRowDominantFinalizedResidualLeadingCorrection,
    Real.norm_eq_abs] using
    (gjeRowDominantFinalized_printedResidualLeading_difference_isBigO F i).norm_left

/-- The literal terminal remainder is componentwise `O(u^2)`. -/
theorem gjeRowDominantFinalizedResidualRemainder_family_isBigO_u_sq
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) (i : Fin n) :
    (fun t => gjeRowDominantFinalizedResidualRemainder F t i)
      =O[l] (fun t => (F.gje.model t).u ^ 2) := by
  let unit : I -> Real := fun t => (F.gje.model t).u
  have hu : unit =O[l] unit := Asymptotics.isBigO_refl _ l
  have hlead :=
    gjeRowDominantFinalizedResidualLeadingCorrection_family_isBigO_u F i
  have hscaled : (fun t => 8 * (n : Real) * unit t *
      gjeRowDominantFinalizedResidualLeadingCorrection F t i)
      =O[l] (fun t => unit t ^ 2) := by
    simpa only [pow_two, mul_assoc] using
      (hu.mul hlead).const_mul_left (8 * (n : Real))
  have hterminal : (fun t => gjeRowDominantFinalizedResidualTerminal F t i)
      =O[l] (fun t => unit t ^ 2) := by
    simpa only [gjeRowDominantFinalizedResidualTerminal, unit] using
      (gjeFinalizedFamily_endpoint F.gje A_inv x
        F.source_inverse.1 F.exact_solution).2.1 i
  simpa only [gjeRowDominantFinalizedResidualRemainder, unit] using
    hscaled.add hterminal

/-- rowwise residual bound for the actual returned
vector.  The named remainder includes both the actual terminal and
the computed-to-exact factor transfer. -/
theorem gjeRowDominantFinalized_residual_bound
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    forall t i,
      |b i - matMulVec n A (gjeFinalizedFamilyOutput F.gje t) i| <=
        32 * (n : Real) ^ 2 * (F.gje.model t).u *
            (Finset.univ.sum (fun j : Fin n => |A i j|)) *
            (Finset.univ.sum (fun j : Fin n =>
              |gjeFinalizedFamilyOutput F.gje t j|)) +
          gjeRowDominantFinalizedResidualRemainder F t i := by
  intro t i
  let xhat := gjeFinalizedFamilyOutput F.gje t
  let computed := gjeResidualS2 n (F.gje.L_hat t)
    (gjeRowDominantFinalizedPrintedX F t) (F.gje.initial t).matrix xhat i
  let exact := gjeResidualS2 n F.L
    (gjeRowDominantWeakExactX n F.U F.U_inv) F.U xhat i
  have hraw :=
    (gjeFinalizedFamily_endpoint F.gje A_inv x
      F.source_inverse.1 F.exact_solution).1 t i
  have hreplace : computed <= exact + |computed - exact| := by
    linarith [le_abs_self (computed - exact)]
  have hcoef : 0 <= 8 * (n : Real) * (F.gje.model t).u :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
      (F.gje.model t).u_nonneg
  have hscaled := mul_le_mul_of_nonneg_left hreplace hcoef
  have hURow := matrixInverseExactNoPivotLU_upper A F.L F.U
    F.row_diag_dominant F.determinant_ne_zero F.exact_lu
  have hlead := gjeRowDominant_residual_leading_object_le
    n (F.gje.model t) A F.L F.U F.U_inv xhat F.exact_lu hURow
      F.exact_upper_inverse i
  calc
    |b i - matMulVec n A (gjeFinalizedFamilyOutput F.gje t) i| <=
        8 * (n : Real) * (F.gje.model t).u * computed +
          gjeRowDominantFinalizedResidualTerminal F t i := by
      simpa only [computed, xhat, gjeRowDominantFinalizedPrintedX,
        gjeRowDominantFinalizedResidualTerminal] using hraw
    _ <= 8 * (n : Real) * (F.gje.model t).u *
          (exact + |computed - exact|) +
          gjeRowDominantFinalizedResidualTerminal F t i :=
      add_le_add hscaled (le_refl _)
    _ = 8 * (n : Real) * (F.gje.model t).u * exact +
          gjeRowDominantFinalizedResidualRemainder F t i := by
      simp only [gjeRowDominantFinalizedResidualRemainder,
        gjeRowDominantFinalizedResidualLeadingCorrection, computed, exact,
        xhat]
      ring
    _ <= 32 * (n : Real) ^ 2 * (F.gje.model t).u *
            (Finset.univ.sum (fun j : Fin n => |A i j|)) *
            (Finset.univ.sum (fun j : Fin n =>
              |gjeFinalizedFamilyOutput F.gje t j|)) +
          gjeRowDominantFinalizedResidualRemainder F t i := by
      simpa only [exact, xhat, gjeRowDominantWeakExactX, add_comm] using
        add_le_add_right hlead
          (gjeRowDominantFinalizedResidualRemainder F t i)

/-- Family-level literal residual closure of. -/
theorem gjeRowDominantFinalized_residual_vanishing_family_endpoint
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    (forall t i,
      |b i - matMulVec n A (gjeFinalizedFamilyOutput F.gje t) i| <=
        32 * (n : Real) ^ 2 * (F.gje.model t).u *
            (Finset.univ.sum (fun j : Fin n => |A i j|)) *
            (Finset.univ.sum (fun j : Fin n =>
              |gjeFinalizedFamilyOutput F.gje t j|)) +
          gjeRowDominantFinalizedResidualRemainder F t i) /\
      forall i, (fun t => gjeRowDominantFinalizedResidualRemainder F t i)
        =O[l] (fun t => (F.gje.model t).u ^ 2) := by
  exact ⟨gjeRowDominantFinalized_residual_bound F,
    gjeRowDominantFinalizedResidualRemainder_family_isBigO_u_sq F⟩

theorem gjeRowDominantFinalized_forwardT1_difference_isBigO
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    VectorFamilyIsBigO l
      (fun t i =>
        gjeForwardT1 n A_inv (F.gje.L_hat t)
            (F.gje.initial t).matrix
            (gjeFinalizedFamilyOutput F.gje t) i -
          gjeForwardT1 n A_inv F.L F.U
            (gjeFinalizedFamilyOutput F.gje t) i)
      (fun t => (F.gje.model t).u) := by
  let unit : I -> Real := fun t => (F.gje.model t).u
  have hprox := gjeRowDominantFinalized_factorProximity_isBigO F
  have hxabs := vectorFamily_abs_isBigOOne F.gje.output_isBigO_one
  have hUabsOne := matrixFamily_abs_isBigOOne F.gje.U_hat_isBigO_one
  have hUabsDiff := matrixFamily_absDifference_isBigO F.U hprox.2
  have hUactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|)) :=
    matrixVectorFamily_mul_isBigOOne hUabsOne hxabs
  have hUactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |(F.gje.initial t).matrix a j|)
            (fun j => |gjeFinalizedFamilyOutput F.gje t j|) i -
          matMulVec n (absMatrix n F.U)
            (fun j => |gjeFinalizedFamilyOutput F.gje t j|) i) unit :=
    matrixVectorFamily_actionDifference_isBigO
      (M := fun t i j => |(F.gje.initial t).matrix i j|) (absMatrix n F.U)
      (by simpa only [absMatrix] using hUabsDiff) hxabs
  have hLabsOne := matrixFamily_abs_isBigOOne F.gje.L_hat_isBigO_one
  have hLabsDiff := matrixFamily_absDifference_isBigO F.L hprox.1
  have hLactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n (fun i j => |F.gje.L_hat t i j|)
        (matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
          (fun i => |gjeFinalizedFamilyOutput F.gje t i|))) :=
    matrixVectorFamily_mul_isBigOOne hLabsOne hUactionOne
  have hLactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |F.gje.L_hat t a j|)
            (matMulVec n (fun a j => |(F.gje.initial t).matrix a j|)
              (fun j => |gjeFinalizedFamilyOutput F.gje t j|)) i -
          matMulVec n (absMatrix n F.L)
            (matMulVec n (absMatrix n F.U)
              (fun j => |gjeFinalizedFamilyOutput F.gje t j|)) i) unit :=
    matrixVectorFamily_productDifference_isBigO
      (M := fun t i j => |F.gje.L_hat t i j|) (A := absMatrix n F.L)
      (x := fun t => matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|))
      (y := fun t => matMulVec n (absMatrix n F.U)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|))
      (by simpa only [absMatrix] using hLabsDiff) hUactionDiff hUactionOne
  have hfinal := fixedMatrix_vectorDifference_isBigO
    (absMatrix n A_inv) hLactionDiff
  simpa only [gjeForwardT1, absMatrix, absVec] using! hfinal

theorem gjeRowDominantFinalized_forwardT2_difference_isBigO
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    VectorFamilyIsBigO l
      (fun t i =>
        gjeForwardT2 n (absMatrix n (F.gje.U_inv t))
            (F.gje.initial t).matrix
            (gjeFinalizedFamilyOutput F.gje t) i -
          gjeForwardT2 n (absMatrix n F.U_inv) F.U
            (gjeFinalizedFamilyOutput F.gje t) i)
      (fun t => (F.gje.model t).u) := by
  let unit : I -> Real := fun t => (F.gje.model t).u
  have hprox := gjeRowDominantFinalized_factorProximity_isBigO F
  have hInv := gjeRowDominantFinalized_inverseProximity_isBigO F
  have hxabs := vectorFamily_abs_isBigOOne F.gje.output_isBigO_one
  have hUabsOne := matrixFamily_abs_isBigOOne F.gje.U_hat_isBigO_one
  have hUabsDiff := matrixFamily_absDifference_isBigO F.U hprox.2
  have hUactionOne : VectorFamilyIsBigOOne l
      (fun t => matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
        (fun i => |gjeFinalizedFamilyOutput F.gje t i|)) :=
    matrixVectorFamily_mul_isBigOOne hUabsOne hxabs
  have hUactionDiff : VectorFamilyIsBigO l
      (fun t i =>
        matMulVec n (fun a j => |(F.gje.initial t).matrix a j|)
            (fun j => |gjeFinalizedFamilyOutput F.gje t j|) i -
          matMulVec n (absMatrix n F.U)
            (fun j => |gjeFinalizedFamilyOutput F.gje t j|) i) unit :=
    matrixVectorFamily_actionDifference_isBigO
      (M := fun t i j => |(F.gje.initial t).matrix i j|) (absMatrix n F.U)
      (by simpa only [absMatrix] using hUabsDiff) hxabs
  have hInvAbsDiff := matrixFamily_absDifference_isBigO F.U_inv hInv
  have hfinal := matrixVectorFamily_productDifference_isBigO
    (M := fun t i j => |F.gje.U_inv t i j|) (A := absMatrix n F.U_inv)
    (x := fun t => matMulVec n (fun i j => |(F.gje.initial t).matrix i j|)
      (fun i => |gjeFinalizedFamilyOutput F.gje t i|))
    (y := fun t => matMulVec n (absMatrix n F.U)
      (fun i => |gjeFinalizedFamilyOutput F.gje t i|))
    (by simpa only [absMatrix] using hInvAbsDiff) hUactionDiff hUactionOne
  simpa only [gjeForwardT2, absMatrix, absVec] using! hfinal

theorem gjeRowDominantFinalized_forwardCore_difference_isBigO
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    VectorFamilyIsBigO l
      (fun t i =>
        (gjeForwardT1 n A_inv (F.gje.L_hat t)
            (F.gje.initial t).matrix
            (gjeFinalizedFamilyOutput F.gje t) i +
          3 * gjeForwardT2 n (absMatrix n (F.gje.U_inv t))
            (F.gje.initial t).matrix
            (gjeFinalizedFamilyOutput F.gje t) i) -
        (gjeForwardT1 n A_inv F.L F.U
            (gjeFinalizedFamilyOutput F.gje t) i +
          3 * gjeForwardT2 n (absMatrix n F.U_inv) F.U
            (gjeFinalizedFamilyOutput F.gje t) i))
      (fun t => (F.gje.model t).u) := by
  intro i
  have h1 := gjeRowDominantFinalized_forwardT1_difference_isBigO F i
  have h2 := gjeRowDominantFinalized_forwardT2_difference_isBigO F i
  have h := h1.add (h2.const_mul_left (3 : Real))
  convert h using 1
  funext t
  ring

/-- The relative infinity norm of the literal terminal vector is
`O(u^2)`. -/
theorem gjeRowDominantFinalizedForwardRelativeTerminal_family_isBigO_u_sq
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    (fun t => gjeRowDominantFinalizedForwardRelativeTerminal F t)
      =O[l] (fun t => (F.gje.model t).u ^ 2) := by
  have hvec : VectorFamilyIsBigO l
      (fun t i => gjeRowDominantFinalizedForwardTerminalVector F t i)
      (fun t => (F.gje.model t).u ^ 2) := by
    intro i
    simpa only [gjeRowDominantFinalizedForwardTerminalVector] using
      (gjeFinalizedFamily_endpoint F.gje A_inv x
        F.source_inverse.1 F.exact_solution).2.2.2 i
  have hnorm := vectorFamily_infNorm_isBigO hvec
  have hscaled := hnorm.const_mul_left (infNormVec x)⁻¹
  simpa only [gjeRowDominantFinalizedForwardRelativeTerminal,
    div_eq_mul_inv, mul_comm] using hscaled

theorem gjeRowDominantFinalizedForwardVectorRemainder_family_isBigO_u_sq
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    VectorFamilyIsBigO l
      (gjeRowDominantFinalizedForwardVectorRemainder F)
      (fun t => (F.gje.model t).u ^ 2) := by
  let unit : I -> Real := fun t => (F.gje.model t).u
  have hu : unit =O[l] unit := Asymptotics.isBigO_refl _ l
  have hcore := gjeRowDominantFinalized_forwardCore_difference_isBigO F
  intro i
  have hscaled := (hu.mul (hcore i)).const_mul_left (2 * (n : Real))
  have hlead : (fun t => 2 * (n : Real) * unit t *
      ((gjeForwardT1 n A_inv (F.gje.L_hat t)
          (F.gje.initial t).matrix
          (gjeFinalizedFamilyOutput F.gje t) i +
        3 * gjeForwardT2 n (absMatrix n (F.gje.U_inv t))
          (F.gje.initial t).matrix
          (gjeFinalizedFamilyOutput F.gje t) i) -
       (gjeForwardT1 n A_inv F.L F.U
          (gjeFinalizedFamilyOutput F.gje t) i +
        3 * gjeForwardT2 n (absMatrix n F.U_inv) F.U
          (gjeFinalizedFamilyOutput F.gje t) i)))
      =O[l] (fun t => unit t ^ 2) := by
    simpa only [pow_two, mul_assoc] using hscaled
  have hterminal : (fun t =>
      gjeRowDominantFinalizedForwardTerminalVector F t i)
      =O[l] (fun t => unit t ^ 2) := by
    simpa only [gjeRowDominantFinalizedForwardTerminalVector, unit] using
      (gjeFinalizedFamily_endpoint F.gje A_inv x
        F.source_inverse.1 F.exact_solution).2.2.2 i
  simpa only [gjeRowDominantFinalizedForwardVectorRemainder, unit] using
    hlead.add hterminal

theorem gjeRowDominantFinalizedForwardRelativeRemainder_family_isBigO_u_sq
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    (fun t => gjeRowDominantFinalizedForwardRelativeRemainder F t)
      =O[l] (fun t => (F.gje.model t).u ^ 2) := by
  have hnorm := vectorFamily_infNorm_isBigO
    (gjeRowDominantFinalizedForwardVectorRemainder_family_isBigO_u_sq F)
  have hscaled := hnorm.const_mul_left (infNormVec x)⁻¹
  simpa only [gjeRowDominantFinalizedForwardRelativeRemainder,
    div_eq_mul_inv, mul_comm] using hscaled

/-- Intermediate forward bound with the actual-output norm ratio.  Its
leading coefficient is obtained from the fixed exact row-dominant factors;
all computed-factor effects are in the explicit quadratic remainder. -/
theorem gjeRowDominantFinalized_forward_bound
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    forall t,
      infNormVec (fun i =>
          x i - gjeFinalizedFamilyOutput F.gje t i) / infNormVec x <=
        4 * (n : Real) ^ 3 * (F.gje.model t).u *
            (kappaInf n
              (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
              A A_inv + 3) *
            (infNormVec (gjeFinalizedFamilyOutput F.gje t) /
              infNormVec x) +
          gjeRowDominantFinalizedForwardRelativeRemainder F t := by
  intro t
  let xhat := gjeFinalizedFamilyOutput F.gje t
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos
  have hraw :=
    (gjeFinalizedFamily_endpoint F.gje A_inv x
      F.source_inverse.1 F.exact_solution).2.2.1 t
  have hURow := matrixInverseExactNoPivotLU_upper A F.L F.U
    F.row_diag_dominant F.determinant_ne_zero F.exact_lu
  have hFactProduct : LUFactSpec n
      (gjeRowDominantComputedProduct n F.L F.U) F.L F.U := {
    L_diag := F.exact_lu.L_diag
    L_upper_zero := F.exact_lu.L_upper_zero
    U_lower_zero := F.exact_lu.U_lower_zero
    product_eq := by intro i j; rfl
  }
  have hProductEq : gjeRowDominantComputedProduct n F.L F.U = A := by
    funext i j
    simpa only [gjeRowDominantComputedProduct, matMul] using
      F.exact_lu.product_eq i j
  have hProductNorm :
      infNorm (gjeRowDominantComputedProduct n F.L F.U) <=
        infNorm A / (1 : Real) := by
    rw [hProductEq, div_one]
  have hExactLead := gjeRowDominant_forward_leading_infNorm_le
    n (F.gje.model t) hn A A_inv F.L F.U F.U_inv xhat hFactProduct
      hURow F.exact_upper_inverse (1 : Real) zero_lt_one hProductNorm
  let exactLead : Fin n -> Real := fun i =>
    2 * (n : Real) * (F.gje.model t).u *
        gjeForwardT1 n A_inv F.L F.U xhat i +
      6 * (n : Real) * (F.gje.model t).u *
        gjeForwardT2 n (absMatrix n F.U_inv) F.U xhat i
  let rem : Fin n -> Real := fun i =>
    gjeRowDominantFinalizedForwardVectorRemainder F t i
  have hpoint : forall i, |x i - xhat i| <= exactLead i + rem i := by
    intro i
    calc
      |x i - xhat i| <=
          2 * (n : Real) * (F.gje.model t).u *
              (gjeForwardT1 n A_inv (F.gje.L_hat t)
                  (F.gje.initial t).matrix xhat i +
                3 * gjeForwardT2 n
                  (absMatrix n (F.gje.U_inv t))
                  (F.gje.initial t).matrix xhat i) +
            gjeRowDominantFinalizedForwardTerminalVector F t i := by
        simpa only [xhat, gjeRowDominantFinalizedForwardTerminalVector,
          mul_add, mul_assoc] using hraw i
      _ = exactLead i + rem i := by
        dsimp [exactLead, rem]
        unfold gjeRowDominantFinalizedForwardVectorRemainder
        ring
  have hnormSplit : infNormVec (fun i => x i - xhat i) <=
      infNormVec exactLead + infNormVec rem := by
    apply infNormVec_le_of_abs_le
    · intro i
      calc
        |x i - xhat i| <= exactLead i + rem i := hpoint i
        _ <= |exactLead i| + |rem i| :=
          add_le_add (le_abs_self _) (le_abs_self _)
        _ <= infNormVec exactLead + infNormVec rem :=
          add_le_add (abs_le_infNormVec exactLead i) (abs_le_infNormVec rem i)
    · exact add_nonneg (infNormVec_nonneg exactLead) (infNormVec_nonneg rem)
  have hlead : infNormVec exactLead <=
      4 * (n : Real) ^ 3 * (F.gje.model t).u *
        (kappaInf n hn A A_inv + 3) * infNormVec xhat := by
    simpa only [exactLead, div_one] using hExactLead
  have hnorm : infNormVec (fun i => x i - xhat i) <=
      4 * (n : Real) ^ 3 * (F.gje.model t).u *
          (kappaInf n hn A A_inv + 3) * infNormVec xhat +
        infNormVec rem :=
    le_trans hnormSplit (add_le_add hlead (le_refl _))
  calc
    infNormVec (fun i =>
        x i - gjeFinalizedFamilyOutput F.gje t i) / infNormVec x <=
        (4 * (n : Real) ^ 3 * (F.gje.model t).u *
            (kappaInf n hn A A_inv + 3) * infNormVec xhat +
          infNormVec rem) / infNormVec x := by
      simpa only [xhat] using
        div_le_div_of_nonneg_right hnorm F.exact_solution_nonzero.le
    _ = 4 * (n : Real) ^ 3 * (F.gje.model t).u *
            (kappaInf n hn A A_inv + 3) *
            (infNormVec (gjeFinalizedFamilyOutput F.gje t) /
              infNormVec x) +
          gjeRowDominantFinalizedForwardRelativeRemainder F t := by
      rw [add_div]
      unfold gjeRowDominantFinalizedForwardRelativeRemainder
      dsimp [rem, xhat]
      ring

/-- The denominator correction and the rescaled full forward remainder are
together `O(u^2)`. -/
theorem gjeRowDominantFinalizedForwardPrintedRemainder_family_isBigO_u_sq
    {I : Type*} {l : Filter I} {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    (fun t => gjeRowDominantFinalizedForwardPrintedRemainder F t)
      =O[l] (fun t => (F.gje.model t).u ^ 2) := by
  let unit : I -> Real := fun t => (F.gje.model t).u
  let C : I -> Real := gjeRowDominantFinalizedForwardLeadingCoefficient F
  let rho : I -> Real := fun t =>
    gjeRowDominantFinalizedForwardRelativeRemainder F t
  let K : Real := 4 * (n : Real) ^ 3 *
    (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
      A A_inv + 3)
  have hCeq : C = fun t => K * unit t := by
    funext t
    dsimp [C, K, unit, gjeRowDominantFinalizedForwardLeadingCoefficient]
    ring
  have hunit : unit =O[l] unit := Asymptotics.isBigO_refl _ l
  have hC : C =O[l] unit := by
    rw [hCeq]
    exact hunit.const_mul_left K
  have hCsq : (fun t => C t ^ 2) =O[l] (fun t => unit t ^ 2) := by
    simpa only [pow_two] using hC.mul hC
  have hCzero : Tendsto C l (nhds 0) := by
    simpa only [C] using
      gjeRowDominantFinalizedForwardLeadingCoefficient_tendsto_zero F
  have hden : Tendsto (fun t => 1 - C t) l (nhds 1) := by
    simpa using hCzero.const_sub 1
  have hinvOne : (fun t => (1 - C t)⁻¹) =O[l]
      (fun _ : I => (1 : Real)) := by
    have hinv : Tendsto (fun t => (1 - C t)⁻¹) l (nhds (1 : Real)) := by
      simpa using hden.inv₀ one_ne_zero
    exact hinv.isBigO_one Real
  have hterm1 : (fun t => C t ^ 2 / (1 - C t)) =O[l]
      (fun t => unit t ^ 2) := by
    simpa only [div_eq_mul_inv, mul_one] using hCsq.mul hinvOne
  have hrho : rho =O[l] (fun t => unit t ^ 2) := by
    simpa only [rho, unit] using
      gjeRowDominantFinalizedForwardRelativeRemainder_family_isBigO_u_sq F
  have hterm2 : (fun t => rho t / (1 - C t)) =O[l]
      (fun t => unit t ^ 2) := by
    simpa only [div_eq_mul_inv, mul_one] using hrho.mul hinvOne
  simpa only [gjeRowDominantFinalizedForwardPrintedRemainder,
    C, rho, unit] using hterm1.add hterm2

/-- Ratio-free printed forward bound whenever the leading coefficient is
below one. -/
theorem gjeRowDominantFinalized_forward_printed_bound_of_coefficient_lt_one
    {I : Type*} {l : Filter I} [NeBot l] {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x)
    (t : I)
    (hsmall : gjeRowDominantFinalizedForwardLeadingCoefficient F t < 1) :
    infNormVec (fun i =>
        x i - gjeFinalizedFamilyOutput F.gje t i) / infNormVec x <=
      4 * (n : Real) ^ 3 * (F.gje.model t).u *
          (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
            A A_inv + 3) +
        gjeRowDominantFinalizedForwardPrintedRemainder F t := by
  let xhat := gjeFinalizedFamilyOutput F.gje t
  let e : Real := infNormVec (fun i => x i - xhat i) / infNormVec x
  let ratio : Real := infNormVec xhat / infNormVec x
  let rho : Real := gjeRowDominantFinalizedForwardRelativeRemainder F t
  let C : Real := gjeRowDominantFinalizedForwardLeadingCoefficient F t
  have hbase : e <= C * ratio + rho := by
    simpa only [e, ratio, rho, C, xhat,
      gjeRowDominantFinalizedForwardLeadingCoefficient] using
      gjeRowDominantFinalized_forward_bound F t
  have hratio : ratio <= 1 + e := by
    dsimp only [ratio, e]
    apply (div_le_iff₀ F.exact_solution_nonzero).2
    calc
      infNormVec xhat <=
          infNormVec x + infNormVec (fun i => x i - xhat i) :=
        infNormVec_approx_le_exact_add_error x xhat
      _ = (1 + infNormVec (fun i => x i - xhat i) / infNormVec x) *
          infNormVec x := by
        field_simp [F.exact_solution_nonzero.ne']
  have hCnonneg : 0 <= C := by
    exact gjeRowDominantFinalizedForwardLeadingCoefficient_nonneg F t
  have hraw : e <= C * (1 + e) + rho := by
    exact le_trans hbase
      (add_le_add (mul_le_mul_of_nonneg_left hratio hCnonneg) (le_refl rho))
  have hdenpos : 0 < 1 - C := sub_pos.mpr hsmall
  have hmult : e * (1 - C) <= C + rho := by
    nlinarith [hraw]
  have hdiv : e <= (C + rho) / (1 - C) :=
    (le_div_iff₀ hdenpos).2 hmult
  have hdecomp : (C + rho) / (1 - C) =
      C + (C ^ 2 / (1 - C) + rho / (1 - C)) := by
    field_simp [ne_of_gt hdenpos]
    ring
  calc
    infNormVec (fun i =>
        x i - gjeFinalizedFamilyOutput F.gje t i) /
        infNormVec x = e := rfl
    _ <= (C + rho) / (1 - C) := hdiv
    _ = C + (C ^ 2 / (1 - C) + rho / (1 - C)) := hdecomp
    _ = 4 * (n : Real) ^ 3 * (F.gje.model t).u *
          (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
            A A_inv + 3) +
        gjeRowDominantFinalizedForwardPrintedRemainder F t := by
      rfl

/-- Along a vanishing-roundoff family the bootstrap condition `C(u)<1`
holds eventually, so the printed coefficient contains no computed/exact norm
ratio. -/
theorem gjeRowDominantFinalized_forward_printed_eventually
    {I : Type*} {l : Filter I} [NeBot l] {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    ∀ᶠ t in l,
      infNormVec (fun i =>
          x i - gjeFinalizedFamilyOutput F.gje t i) / infNormVec x <=
        4 * (n : Real) ^ 3 * (F.gje.model t).u *
            (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
              A A_inv + 3) +
          gjeRowDominantFinalizedForwardPrintedRemainder F t := by
  have hzero :=
    gjeRowDominantFinalizedForwardLeadingCoefficient_tendsto_zero F
  have hsmall : ∀ᶠ t in l,
      gjeRowDominantFinalizedForwardLeadingCoefficient F t < 1 :=
    (tendsto_order.1 hzero).2 1 zero_lt_one
  filter_upwards [hsmall] with t ht
  exact
    gjeRowDominantFinalized_forward_printed_bound_of_coefficient_lt_one F t ht

/-- Family-level ratio-free forward closure of. -/
theorem gjeRowDominantFinalized_forward_vanishing_family_endpoint
    {I : Type*} {l : Filter I} [NeBot l] {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    (∀ᶠ t in l,
      infNormVec (fun i =>
          x i - gjeFinalizedFamilyOutput F.gje t i) / infNormVec x <=
        4 * (n : Real) ^ 3 * (F.gje.model t).u *
            (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
              A A_inv + 3) +
          gjeRowDominantFinalizedForwardPrintedRemainder F t) /\
      (fun t => gjeRowDominantFinalizedForwardPrintedRemainder F t)
        =O[l] (fun t => (F.gje.model t).u ^ 2) := by
  exact ⟨gjeRowDominantFinalized_forward_printed_eventually F,
    gjeRowDominantFinalizedForwardPrintedRemainder_family_isBigO_u_sq F⟩

/-- literal actual-output family endpoint.**
Both printed estimates use the componentwise `fl_div` result.  Their named
remainders contain the actual the relevant relations terminals and the derived
`u * O(u)` transfer from computed factors to fixed exact row-dominant factors;
the forward remainder also contains the exact bootstrap correction.  Both
remainders are proved `O(u^2)`. -/
theorem gjeRowDominantFinalized_vanishing_family_endpoint
    {I : Type*} {l : Filter I} [NeBot l] {n : Nat}
    {A A_inv : Fin n -> Fin n -> Real} {b x : Fin n -> Real}
    (F : GJERowDominantFinalizedRunFamily I l n A A_inv b x) :
    ((forall t i,
      |b i - matMulVec n A (gjeFinalizedFamilyOutput F.gje t) i| <=
        32 * (n : Real) ^ 2 * (F.gje.model t).u *
            (Finset.univ.sum (fun j : Fin n => |A i j|)) *
            (Finset.univ.sum (fun j : Fin n =>
              |gjeFinalizedFamilyOutput F.gje t j|)) +
          gjeRowDominantFinalizedResidualRemainder F t i) /\
      forall i, (fun t => gjeRowDominantFinalizedResidualRemainder F t i)
        =O[l] (fun t => (F.gje.model t).u ^ 2)) /\
    ((∀ᶠ t in l,
      infNormVec (fun i =>
          x i - gjeFinalizedFamilyOutput F.gje t i) / infNormVec x <=
        4 * (n : Real) ^ 3 * (F.gje.model t).u *
            (kappaInf n (lt_of_lt_of_le Nat.zero_lt_one F.gje.dimension_pos)
              A A_inv + 3) +
          gjeRowDominantFinalizedForwardPrintedRemainder F t) /\
      (fun t => gjeRowDominantFinalizedForwardPrintedRemainder F t)
        =O[l] (fun t => (F.gje.model t).u ^ 2)) := by
  exact ⟨gjeRowDominantFinalized_residual_vanishing_family_endpoint F,
    gjeRowDominantFinalized_forward_vanishing_family_endpoint F⟩

end MatrixInverseAnalysis
end NumStability
