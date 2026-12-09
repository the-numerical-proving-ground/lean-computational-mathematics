import ComputationalMathematics.Algorithms.LinearSystems.GaussJordan.ErrorAnalysis.GaussJordan
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Analysis.FirstOrder.MatrixFamilies.AsymptoticFamilies
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Accumulation.GaussJordanAccumulation
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Pivoting.GaussJordanPivoting
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanQConstruction
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.ForwardError.EliminationFamilies.CoefficientAsymptotics
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.ForwardError.ForwardError.GJEAsymptoticFamilies
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.ForwardError.ForwardError.GJEPrintedEnvelopeClosure
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.ForwardError.ForwardError.GaussJordanForwardStability
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.ForwardError.PrintedEnvelopes.CorrectionBounds

/-!
# VanishingEndpoints

Canonical destination for the. declarations relocated from the
historical path `NumStability.Algorithms.Ch14GJETheorem145SourceClosure` during wave R08.
Holds 7 declaration(s): 7 public.

Declaration names, kinds, signatures and visibilities are unchanged; the
authored-private declarations keep their names and change only their
mangled module owner, per the reviewed R08 private-normalization map.
-/

open Filter Asymptotics
open Finset BigOperators
open scoped Topology
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/--  (14.30a-c), source-active trace with the printed
`|Uhat||Uhat^-1|` envelope and explicit `O(u^2)` corrections. -/
theorem gjeSourceTrace_stage2_backward_error_stage2_backward_error_printed_vanishing_family_endpoint
    {iota : Type*} {l : Filter iota} [NeBot l] {n : Nat}
    {A : Fin n -> Fin n -> Real} {b : Fin n -> Real}
    (R : GJESourceFamily iota l n A b)
    (U_inv : iota -> Fin n -> Fin n -> Real)
    (hUinv : forall t, IsRightInverse n (R.state t).matrix (U_inv t))
    (hUinv_one : MatrixFamilyIsBigOOne l U_inv) :
    exists DeltaU : iota -> Fin n -> Fin n -> Real,
      exists Deltay : iota -> Fin n -> Real,
      (forall t i,
        ∑ j : Fin n,
          ((R.state t).matrix i j + DeltaU t i j) * R.x_hat t j =
            (R.state t).rhs i + Deltay t i) /\
      (forall t i j, |DeltaU t i j| <=
        gje_c₃ (R.model t) n *
          matMul n
            (gjePrintedUinvEnvelope
              (gjeSourcePrintedEnvelopeFamily R U_inv hUinv
                hUinv_one) t)
            (absMatrix n (R.state t).matrix) i j +
          gje1430bPrintedRemainder
            (gjeSourcePrintedEnvelopeFamily R U_inv hUinv
              hUinv_one) t i j) /\
      (forall t i, |Deltay t i| <=
        gje_c₃ (R.model t) n *
          matMulVec n
            (gjePrintedUinvEnvelope
              (gjeSourcePrintedEnvelopeFamily R U_inv hUinv
                hUinv_one) t)
            (absVec n (R.state t).rhs) i +
          gje1430cPrintedRemainder
            (gjeSourcePrintedEnvelopeFamily R U_inv hUinv
              hUinv_one) (fun q => (R.state q).rhs) t i) /\
      (forall i j,
        (fun t => gje1430bPrintedRemainder
          (gjeSourcePrintedEnvelopeFamily R U_inv hUinv
            hUinv_one) t i j)
          =O[l] (fun t => (R.model t).u ^ 2)) /\
      (forall i,
        (fun t => gje1430cPrintedRemainder
          (gjeSourcePrintedEnvelopeFamily R U_inv hUinv
            hUinv_one) (fun q => (R.state q).rhs) t i)
          =O[l] (fun t => (R.model t).u ^ 2)) := by
  let F := gjeSourcePrintedEnvelopeFamily R U_inv hUinv hUinv_one
  have hwitness : forall t,
      exists DeltaU : Fin n -> Fin n -> Real,
        exists Deltay : Fin n -> Real,
        (forall i : Fin n,
          ∑ j : Fin n,
            ((R.state t).matrix i j + DeltaU i j) * R.x_hat t j =
              (R.state t).rhs i + Deltay i) /\
        (forall i j : Fin n, |DeltaU i j| <= gje_c₃ (R.model t) n *
          ∑ k : Fin n,
            |gjeSourceFamilyXabs R t i k| *
              |(R.state t).matrix k j|) /\
        (forall i : Fin n, |Deltay i| <= gje_c₃ (R.model t) n *
          ∑ j : Fin n,
            |gjeSourceFamilyXabs R t i j| *
              |(R.state t).rhs j|) := by
    intro t
    simpa [gjeSourceFamilyXabs] using
      gjeSourceTrace_stage2_backward_error
        (R.model t) (R.state t) (R.x_hat t) R.dimension_pos
        (R.valid_three t) (R.lu_certificate t).U_lower_zero
        (R.final_matrix t) (R.final_vector t) (R.pivots_nonzero t)
  choose DeltaU Deltay hEq hDeltaU hDeltay using hwitness
  refine ⟨DeltaU, Deltay, hEq, ?_, ?_, ?_, ?_⟩
  . intro t i j
    have hraw : |DeltaU t i j| <= gje_c₃ (R.model t) n *
        matMul n (gjeExactQPEnvelope F t)
          (absMatrix n (R.state t).matrix) i j := by
      have hEnvelope : gjeExactQPEnvelope F t =
          gjeSourceFamilyXabs R t := by rfl
      calc
        |DeltaU t i j| <= gje_c₃ (R.model t) n *
            ∑ k : Fin n,
              |gjeSourceFamilyXabs R t i k| *
                |(R.state t).matrix k j| := hDeltaU t i j
        _ = gje_c₃ (R.model t) n *
            matMul n (gjeExactQPEnvelope F t)
              (absMatrix n (R.state t).matrix) i j := by
          rw [hEnvelope]
          unfold matMul absMatrix
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [abs_of_nonneg]
          exact gjeXabs_nonneg n
            (gjeSourceStages (R.model t) (R.state t))
            (gjeSourceQ (R.model t) (R.state t)) 1 (n - 1) i k
    have hreplace :=
      gjeExactQPEnvelope_matMul_le_printed_add_correction F t
        (absMatrix n (R.state t).matrix) (fun _ _ => abs_nonneg _) i j
    have hc := gje_c3_nonneg (R.model t) n R.dimension_pos (R.valid_three t)
    calc
      |DeltaU t i j| <= gje_c₃ (R.model t) n *
          matMul n (gjeExactQPEnvelope F t)
            (absMatrix n (R.state t).matrix) i j := hraw
      _ <= gje_c₃ (R.model t) n *
          (matMul n (gjePrintedUinvEnvelope F t)
              (absMatrix n (R.state t).matrix) i j +
            gje_c₃ (R.model t) n *
              matMul n (gjePrintedEnvelopeCorrection F t)
                (absMatrix n (R.state t).matrix) i j) :=
        mul_le_mul_of_nonneg_left hreplace hc
      _ = gje_c₃ (R.model t) n *
          matMul n (gjePrintedUinvEnvelope F t)
            (absMatrix n (R.state t).matrix) i j +
          gje1430bPrintedRemainder F t i j := by
        unfold gje1430bPrintedRemainder
        dsimp only [F, gjeSourcePrintedEnvelopeFamily]
        ring
  . intro t i
    have hraw : |Deltay t i| <= gje_c₃ (R.model t) n *
        matMulVec n (gjeExactQPEnvelope F t)
          (absVec n (R.state t).rhs) i := by
      have hEnvelope : gjeExactQPEnvelope F t =
          gjeSourceFamilyXabs R t := by rfl
      calc
        |Deltay t i| <= gje_c₃ (R.model t) n *
            ∑ j : Fin n,
              |gjeSourceFamilyXabs R t i j| *
                |(R.state t).rhs j| := hDeltay t i
        _ = gje_c₃ (R.model t) n *
            matMulVec n (gjeExactQPEnvelope F t)
              (absVec n (R.state t).rhs) i := by
          rw [hEnvelope]
          unfold matMulVec absVec
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_of_nonneg]
          exact gjeXabs_nonneg n
            (gjeSourceStages (R.model t) (R.state t))
            (gjeSourceQ (R.model t) (R.state t)) 1 (n - 1) i j
    have hreplace :=
      gjeExactQPEnvelope_matMulVec_le_printed_add_correction F t
        (absVec n (R.state t).rhs) (fun _ => abs_nonneg _) i
    have hc := gje_c3_nonneg (R.model t) n R.dimension_pos (R.valid_three t)
    calc
      |Deltay t i| <= gje_c₃ (R.model t) n *
          matMulVec n (gjeExactQPEnvelope F t)
            (absVec n (R.state t).rhs) i := hraw
      _ <= gje_c₃ (R.model t) n *
          (matMulVec n (gjePrintedUinvEnvelope F t)
              (absVec n (R.state t).rhs) i +
            gje_c₃ (R.model t) n *
              matMulVec n (gjePrintedEnvelopeCorrection F t)
                (absVec n (R.state t).rhs) i) :=
        mul_le_mul_of_nonneg_left hreplace hc
      _ = gje_c₃ (R.model t) n *
          matMulVec n (gjePrintedUinvEnvelope F t)
            (absVec n (R.state t).rhs) i +
          gje1430cPrintedRemainder F
            (fun q => (R.state q).rhs) t i := by
        unfold gje1430cPrintedRemainder
        dsimp only [F, gjeSourcePrintedEnvelopeFamily]
        ring
  . intro i j
    exact gje1430bPrintedRemainder_isBigO_unit_sq F i j
  . intro i
    exact gje1430cPrintedRemainder_isBigO_unit_sq F
      (fun q => (R.state q).rhs) R.y_isBigO_one i

/-- Replacing the exact `|Q|Pabs` middle factor in the residual action by
`|Uhat||Uhat^-1|` leaves one explicit factor of `c3`. -/
theorem gjeResidualS2_exact_le_printed_add_correction
    {iota : Type*} {l : Filter iota} {n : Nat}
    (F : GJEPrintedEnvelopeFamily iota l n)
    (L : iota -> Fin n -> Fin n -> Real)
    (x_hat : iota -> Fin n -> Real)
    (t : iota) (i : Fin n) :
    gjeResidualS2 n (L t) (gjeExactQPEnvelope F t)
        (F.U_hat t) (x_hat t) i <=
      gjeResidualS2 n (L t) (gjePrintedUinvEnvelope F t)
          (F.U_hat t) (x_hat t) i +
        gje_c₃ (F.model t) n *
          gjeResidualPrintedEnvelopeCorrection F L x_hat t i := by
  let w := matMulVec n (absMatrix n (F.U_hat t)) (absVec n (x_hat t))
  have hw : forall j : Fin n, 0 <= w j := by
    intro j
    unfold w matMulVec absMatrix absVec
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hinner : forall a : Fin n,
      matMulVec n (gjeExactQPEnvelope F t) w a <=
        matMulVec n (gjePrintedUinvEnvelope F t) w a +
          gje_c₃ (F.model t) n *
            matMulVec n (gjePrintedEnvelopeCorrection F t) w a := by
    intro a
    exact gjeExactQPEnvelope_matMulVec_le_printed_add_correction
      F t w hw a
  have hExactAbs : absMatrix n (gjeExactQPEnvelope F t) =
      gjeExactQPEnvelope F t := by
    funext a k
    exact abs_of_nonneg (gjeExactQPEnvelope_nonneg F t a k)
  have hPrintedAbs : absMatrix n (gjePrintedUinvEnvelope F t) =
      gjePrintedUinvEnvelope F t := by
    funext a k
    exact abs_of_nonneg (gjePrintedUinvEnvelope_nonneg F t a k)
  let p := matMulVec n (gjePrintedUinvEnvelope F t) w
  let cvec := matMulVec n (gjePrintedEnvelopeCorrection F t) w
  have hlin :
      matMulVec n (absMatrix n (L t))
          (fun a => p a + gje_c₃ (F.model t) n * cvec a) i =
        matMulVec n (absMatrix n (L t)) p i +
          gje_c₃ (F.model t) n *
            matMulVec n (absMatrix n (L t)) cvec i := by
    unfold matMulVec
    calc
      ∑ a : Fin n,
          absMatrix n (L t) i a *
            (p a + gje_c₃ (F.model t) n * cvec a) =
        ∑ a : Fin n,
          (absMatrix n (L t) i a * p a +
            gje_c₃ (F.model t) n *
              (absMatrix n (L t) i a * cvec a)) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = (∑ a : Fin n, absMatrix n (L t) i a * p a) +
          ∑ a : Fin n,
            gje_c₃ (F.model t) n *
              (absMatrix n (L t) i a * cvec a) :=
        Finset.sum_add_distrib
      _ = (∑ a : Fin n, absMatrix n (L t) i a * p a) +
          gje_c₃ (F.model t) n *
            ∑ a : Fin n, absMatrix n (L t) i a * cvec a := by
        rw [Finset.mul_sum]
  rw [gjeResidualS2, gjeResidualS2,
    hExactAbs, hPrintedAbs]
  change matMulVec n (absMatrix n (L t))
      (matMulVec n (gjeExactQPEnvelope F t) w) i <= _
  calc
    matMulVec n (absMatrix n (L t))
        (matMulVec n (gjeExactQPEnvelope F t) w) i <=
      matMulVec n (absMatrix n (L t))
        (fun a =>
          matMulVec n (gjePrintedUinvEnvelope F t) w a +
            gje_c₃ (F.model t) n *
              matMulVec n (gjePrintedEnvelopeCorrection F t) w a) i := by
        unfold matMulVec absMatrix
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (hinner a) (abs_nonneg _)
    _ = matMulVec n (absMatrix n (L t))
          (matMulVec n (gjePrintedUinvEnvelope F t) w) i +
        gje_c₃ (F.model t) n *
          gjeResidualPrintedEnvelopeCorrection F L x_hat t i := by
      simpa [p, cvec, w, gjeResidualPrintedEnvelopeCorrection] using hlin

theorem gjeResidualPrintedEnvelopeCorrection_isBigOOne
    {iota : Type*} {l : Filter iota} {n : Nat}
    (F : GJEPrintedEnvelopeFamily iota l n)
    (L : iota -> Fin n -> Fin n -> Real)
    (x_hat : iota -> Fin n -> Real)
    (hL : MatrixFamilyIsBigOOne l L)
    (hx : VectorFamilyIsBigOOne l x_hat) :
    VectorFamilyIsBigOOne l
      (fun t i => gjeResidualPrintedEnvelopeCorrection F L x_hat t i) := by
  have hUx := matrixFamily_mul_vectorFamily_isBigOOne
    (matrixFamily_abs_isBigOOne F.U_hat_isBigO_one)
    (vectorFamily_abs_isBigOOne hx)
  have hCux := matrixFamily_mul_vectorFamily_isBigOOne
    (gjePrintedEnvelopeCorrection_isBigOOne F) hUx
  have hLCux := matrixFamily_mul_vectorFamily_isBigOOne
    (matrixFamily_abs_isBigOOne hL) hCux
  simpa [gjeResidualPrintedEnvelopeCorrection] using! hLCux

theorem gjeSourceResidual1431PrintedRemainder_isBigO_unit_sq
    {iota : Type*} {l : Filter iota} [NeBot l] {n : Nat}
    {A : Fin n -> Fin n -> Real} {b : Fin n -> Real}
    (R : GJESourceFamily iota l n A b)
    (U_inv : iota -> Fin n -> Fin n -> Real)
    (hUinv : forall t, IsRightInverse n (R.state t).matrix (U_inv t))
    (hUinv_one : MatrixFamilyIsBigOOne l U_inv)
    (i : Fin n) :
    (fun t => gjeResidual1431PrintedRemainder R
      (gjeSourcePrintedEnvelopeFamily R U_inv hUinv hUinv_one)
      t i) =O[l] (fun t => (R.model t).u ^ 2) := by
  let F := gjeSourcePrintedEnvelopeFamily R U_inv hUinv hUinv_one
  have hHigher := gjeResidualHigherOrder_family_isBigO n R.model
    R.L_hat (gjeSourceFamilyXabs R)
    (fun t => (R.state t).matrix) (fun t => (R.state t).rhs) R.x_hat
    R.unit_tendsto_zero R.L_hat_isBigO_one
    (gjeSourceFamilyXabs_isBigOOne R) R.U_hat_isBigO_one
    R.y_isBigO_one R.x_hat_isBigO_one i
  have hCorr := gjeResidualPrintedEnvelopeCorrection_isBigOOne
    F R.L_hat R.x_hat R.L_hat_isBigO_one R.x_hat_isBigO_one
  have hu : (fun t => (R.model t).u) =O[l] (fun t => (R.model t).u) :=
    Asymptotics.isBigO_refl _ l
  have hc3 := gje_c3_family_isBigO_unit n R.model R.unit_tendsto_zero
  have hcoeff :
      (fun t => 8 * (n : Real) * (R.model t).u * gje_c₃ (R.model t) n)
        =O[l] (fun t => (R.model t).u ^ 2) := by
    simpa only [pow_two, mul_assoc] using
      (hu.mul hc3).const_mul_left (8 * (n : Real))
  have hterm :
      (fun t =>
        8 * (n : Real) * (R.model t).u * gje_c₃ (R.model t) n *
          gjeResidualPrintedEnvelopeCorrection F R.L_hat R.x_hat t i)
        =O[l] (fun t => (R.model t).u ^ 2) := by
    simpa only [mul_one] using hcoeff.mul (hCorr i)
  simpa [F, gjeResidual1431PrintedRemainder] using hHigher.add hterm

/-- source-active and with the exact leading object
`8*n*u*|Lhat||Uhat||Uhat^-1||Uhat||xhat|`. -/
theorem gjeSourceTrace_residual_printed_vanishing_family_endpoint
    {iota : Type*} {l : Filter iota} [NeBot l] {n : Nat}
    {A : Fin n -> Fin n -> Real} {b : Fin n -> Real}
    (R : GJESourceFamily iota l n A b)
    (U_inv : iota -> Fin n -> Fin n -> Real)
    (hUinv : forall t, IsRightInverse n (R.state t).matrix (U_inv t))
    (hUinv_one : MatrixFamilyIsBigOOne l U_inv) :
    (forall t i,
      |b i - matMulVec n A (R.x_hat t) i| <=
        8 * (n : Real) * (R.model t).u *
          gjeResidualS2 n (R.L_hat t)
            (gjePrintedUinvEnvelope
              (gjeSourcePrintedEnvelopeFamily R U_inv hUinv
                hUinv_one) t)
            (R.state t).matrix (R.x_hat t) i +
        gjeResidual1431PrintedRemainder R
          (gjeSourcePrintedEnvelopeFamily R U_inv hUinv hUinv_one)
          t i) /\
      forall i,
        (fun t => gjeResidual1431PrintedRemainder R
          (gjeSourcePrintedEnvelopeFamily R U_inv hUinv hUinv_one)
          t i) =O[l] (fun t => (R.model t).u ^ 2) := by
  let F := gjeSourcePrintedEnvelopeFamily R U_inv hUinv hUinv_one
  constructor
  . intro t i
    have hRaw := gjeSourceTrace_overall_residual
      (R.model t) A (R.L_hat t) b (R.x_hat t) (R.state t)
      (R.lu_certificate t) (R.valid_n t) R.dimension_pos (R.valid_three t)
      (R.final_matrix t) (R.final_vector t) (R.forward_start t)
      (R.pivots_nonzero t) i
    have hRaw' :
        |b i - matMulVec n A (R.x_hat t) i| <=
          8 * (n : Real) * (R.model t).u *
              gjeResidualS2 n (R.L_hat t)
                (gjeSourceFamilyXabs R t)
                (R.state t).matrix (R.x_hat t) i +
            gjeResidualHigherOrder n (R.model t) (R.L_hat t)
              (gjeSourceFamilyXabs R t) (R.state t).matrix
              (R.state t).rhs (R.x_hat t) i := by
      simpa [gjeSourceFamilyXabs] using hRaw
    have hEnvelope : gjeSourceFamilyXabs R t =
        gjeExactQPEnvelope F t := by rfl
    have hCompare := gjeResidualS2_exact_le_printed_add_correction
      F R.L_hat R.x_hat t i
    rw [<- hEnvelope] at hCompare
    have hLeadNonneg : 0 <= 8 * (n : Real) * (R.model t).u :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
        (R.model t).u_nonneg
    have hScaled := mul_le_mul_of_nonneg_left hCompare hLeadNonneg
    have hScaled' :
        8 * (n : Real) * (R.model t).u *
            gjeResidualS2 n (R.L_hat t)
              (gjeSourceFamilyXabs R t)
              (R.state t).matrix (R.x_hat t) i <=
          8 * (n : Real) * (R.model t).u *
            (gjeResidualS2 n (R.L_hat t)
                (gjePrintedUinvEnvelope F t)
                (R.state t).matrix (R.x_hat t) i +
              gje_c₃ (R.model t) n *
                gjeResidualPrintedEnvelopeCorrection
                  F R.L_hat R.x_hat t i) := by
      simpa [F, gjeSourcePrintedEnvelopeFamily] using hScaled
    change |b i - matMulVec n A (R.x_hat t) i| <=
      8 * (n : Real) * (R.model t).u *
          gjeResidualS2 n (R.L_hat t)
            (gjePrintedUinvEnvelope F t)
            (R.state t).matrix (R.x_hat t) i +
        (gjeResidualHigherOrder n (R.model t) (R.L_hat t)
            (gjeSourceFamilyXabs R t) (R.state t).matrix
            (R.state t).rhs (R.x_hat t) i +
          8 * (n : Real) * (R.model t).u * gje_c₃ (R.model t) n *
            gjeResidualPrintedEnvelopeCorrection
              F R.L_hat R.x_hat t i)
    calc
      |b i - matMulVec n A (R.x_hat t) i| <=
          8 * (n : Real) * (R.model t).u *
              gjeResidualS2 n (R.L_hat t)
                (gjeSourceFamilyXabs R t)
                (R.state t).matrix (R.x_hat t) i +
            gjeResidualHigherOrder n (R.model t) (R.L_hat t)
              (gjeSourceFamilyXabs R t) (R.state t).matrix
              (R.state t).rhs (R.x_hat t) i := hRaw'
      _ <= 8 * (n : Real) * (R.model t).u *
              (gjeResidualS2 n (R.L_hat t)
                  (gjePrintedUinvEnvelope F t)
                  (R.state t).matrix (R.x_hat t) i +
                gje_c₃ (R.model t) n *
                  gjeResidualPrintedEnvelopeCorrection
                    F R.L_hat R.x_hat t i) +
            gjeResidualHigherOrder n (R.model t) (R.L_hat t)
              (gjeSourceFamilyXabs R t) (R.state t).matrix
              (R.state t).rhs (R.x_hat t) i :=
        add_le_add hScaled' (le_refl _)
      _ = _ := by ring
  . intro i
    exact gjeSourceResidual1431PrintedRemainder_isBigO_unit_sq
      R U_inv hUinv hUinv_one i

/-- source-active and with the exact leading object

`2*n*u*(|A^-1||Lhat||Uhat| + 3|Uhat^-1||Uhat|)|xhat|`.

The absolute cumulative-product family used only inside the remainder is
proved `O(1)` from the finite source-stage family. -/
theorem gjeSourceTrace_forward_printed_vanishing_family_endpoint
    {iota : Type*} {l : Filter iota} [NeBot l] {n : Nat}
    {A : Fin n -> Fin n -> Real} {b : Fin n -> Real}
    (R : GJESourceFamily iota l n A b)
    (A_inv : Fin n -> Fin n -> Real)
    (U_inv : iota -> Fin n -> Fin n -> Real)
    (x : Fin n -> Real) (z : iota -> Fin n -> Real)
    (hAinv : IsLeftInverse n A A_inv)
    (hUinv : forall t, IsRightInverse n (R.state t).matrix (U_inv t))
    (hExact : forall i, matMulVec n A x i = b i)
    (hUz : forall t i,
      matMulVec n (R.state t).matrix (z t) i = (R.state t).rhs i)
    (hUinv_one : MatrixFamilyIsBigOOne l U_inv)
    (hz_one : VectorFamilyIsBigOOne l z) :
    (forall t i,
      |x i - R.x_hat t i| <=
        2 * (n : Real) * (R.model t).u *
          (gjeForwardT1 n A_inv (R.L_hat t)
              (R.state t).matrix (R.x_hat t) i +
            3 * gjeForwardT2 n (absMatrix n (U_inv t))
              (R.state t).matrix (R.x_hat t) i) +
        gjeForwardLiteralHigherOrder n (R.model t) A_inv
          (R.L_hat t) (R.state t).matrix
          (gjeSourceFamilyPabs R t) (U_inv t) (z t)
          (R.state t).rhs (R.x_hat t) i) /\
      forall i,
        (fun t => gjeForwardLiteralHigherOrder n (R.model t) A_inv
          (R.L_hat t) (R.state t).matrix
          (gjeSourceFamilyPabs R t) (U_inv t) (z t)
          (R.state t).rhs (R.x_hat t) i)
          =O[l] (fun t => (R.model t).u ^ 2) := by
  constructor
  . intro t i
    simpa [gjeSourceFamilyPabs] using
      gjeSourceTrace_overall_forward
        (R.model t) A A_inv (R.L_hat t) (U_inv t) b x (z t)
        (R.x_hat t) (R.state t) (R.lu_certificate t) hAinv (hUinv t)
        (R.valid_n t) R.dimension_pos (R.valid_three t)
        (R.final_matrix t) (R.final_vector t) (R.forward_start t)
        hExact (hUz t) (R.pivots_nonzero t) i
  . intro i
    exact gjeForwardLiteralHigherOrder_family_isBigO n R.model
      (fun _ => A_inv) R.L_hat (fun t => (R.state t).matrix)
      (gjeSourceFamilyPabs R) U_inv z
      (fun t => (R.state t).rhs) R.x_hat R.unit_tendsto_zero
      (fixedMatrix_family_isBigOOne l A_inv)
      R.L_hat_isBigO_one R.U_hat_isBigO_one
      (gjeSourceFamilyPabs_isBigOOne R) hUinv_one hz_one
      R.y_isBigO_one R.x_hat_isBigO_one i

/-- source-active vanishing-roundoff endpoint.**

Returns both, each with its explicit
remainder and a genuine `O(u^2)` proof on a nontrivial filter. -/
theorem gjeSourceTrace_printed_vanishing_family_endpoint
    {iota : Type*} {l : Filter iota} [NeBot l] {n : Nat}
    {A : Fin n -> Fin n -> Real} {b : Fin n -> Real}
    (R : GJESourceFamily iota l n A b)
    (A_inv : Fin n -> Fin n -> Real)
    (U_inv : iota -> Fin n -> Fin n -> Real)
    (x : Fin n -> Real) (z : iota -> Fin n -> Real)
    (hAinv : IsLeftInverse n A A_inv)
    (hUinv : forall t, IsRightInverse n (R.state t).matrix (U_inv t))
    (hExact : forall i, matMulVec n A x i = b i)
    (hUz : forall t i,
      matMulVec n (R.state t).matrix (z t) i = (R.state t).rhs i)
    (hUinv_one : MatrixFamilyIsBigOOne l U_inv)
    (hz_one : VectorFamilyIsBigOOne l z) :
    ((forall t i,
      |b i - matMulVec n A (R.x_hat t) i| <=
        8 * (n : Real) * (R.model t).u *
          gjeResidualS2 n (R.L_hat t)
            (gjePrintedUinvEnvelope
              (gjeSourcePrintedEnvelopeFamily R U_inv hUinv
                hUinv_one) t)
            (R.state t).matrix (R.x_hat t) i +
        gjeResidual1431PrintedRemainder R
          (gjeSourcePrintedEnvelopeFamily R U_inv hUinv hUinv_one)
          t i) /\
      (forall i,
        (fun t => gjeResidual1431PrintedRemainder R
          (gjeSourcePrintedEnvelopeFamily R U_inv hUinv hUinv_one)
          t i) =O[l] (fun t => (R.model t).u ^ 2))) /\
    ((forall t i,
      |x i - R.x_hat t i| <=
        2 * (n : Real) * (R.model t).u *
          (gjeForwardT1 n A_inv (R.L_hat t)
              (R.state t).matrix (R.x_hat t) i +
            3 * gjeForwardT2 n (absMatrix n (U_inv t))
              (R.state t).matrix (R.x_hat t) i) +
        gjeForwardLiteralHigherOrder n (R.model t) A_inv
          (R.L_hat t) (R.state t).matrix
          (gjeSourceFamilyPabs R t) (U_inv t) (z t)
          (R.state t).rhs (R.x_hat t) i) /\
      (forall i,
        (fun t => gjeForwardLiteralHigherOrder n (R.model t) A_inv
          (R.L_hat t) (R.state t).matrix
          (gjeSourceFamilyPabs R t) (U_inv t) (z t)
          (R.state t).rhs (R.x_hat t) i)
          =O[l] (fun t => (R.model t).u ^ 2))) := by
  exact ⟨
    gjeSourceTrace_residual_printed_vanishing_family_endpoint
      R U_inv hUinv hUinv_one,
    gjeSourceTrace_forward_printed_vanishing_family_endpoint
      R A_inv U_inv x z hAinv hUinv hExact hUz hUinv_one hz_one⟩

end MatrixInverseAnalysis
end NumStability
