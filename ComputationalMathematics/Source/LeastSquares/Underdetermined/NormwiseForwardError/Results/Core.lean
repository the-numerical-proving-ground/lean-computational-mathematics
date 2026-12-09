import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Perturbation.Radius.Core
import ComputationalMathematics.Source.LeastSquares.Underdetermined.NormwiseForwardError.EquationClosure

/-!
# Normwise Forward Error

Historical W04 compatibility facade retaining the exact private reverse closure.
-/

/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/




namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius

/-! # Normwise Forward Error

The perturbation directions satisfy the normwise component budgets

`|DeltaA i j| <= Aop` and `|Deltab i| <= ||b||_2`.

The proof retains the two source terms in. The complementary
projector contributes zero in the square case and one operator-norm factor in
the strictly underdetermined case.  Both matrix occurrences are then bounded
from the supplied operator certificates, giving the factor
`min {3, n - m + 2} * sqrt (m*n)` in the relation.
-/








































































private theorem dimensions_pos_of_rhs_ne_zero
    {m n : Nat} (b : Fin m -> Real) (hmn : m <= n) (hb : b ≠ 0) :
    0 < m /\ 0 < n := by
  have hmne : m ≠ 0 := by
    intro hm
    subst m
    apply hb
    funext i
    exact Fin.elim0 i
  have hm : 0 < m := Nat.pos_of_ne_zero hmne
  exact ⟨hm, lt_of_lt_of_le hm hmn⟩



































































































































































































private theorem normwiseLeastSquaresRectOpNorm2Le_const_mul_abs
    {m n : Nat} (M : Fin m -> Fin n -> Real) (t c : Real)
    (hM : rectOpNorm2Le M c) :
    rectOpNorm2Le (fun i j => t * M i j) (|t| * c) := by
  intro x
  have hscale :
      rectMatMulVec (fun i j => t * M i j) x =
        fun i => t * rectMatMulVec M x i := by
    ext i
    unfold rectMatMulVec
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    vecNorm2 (rectMatMulVec (fun i j => t * M i j) x) =
        |t| * vecNorm2 (rectMatMulVec M x) := by
      rw [hscale, vecNorm2_smul]
    _ <= |t| * (c * vecNorm2 x) :=
      mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)
    _ = (|t| * c) * vecNorm2 x := by ring






























































































/-- The exact source two-term coefficient is bounded using the supplied
    operator certificates and the two constant normwise budgets. -/
theorem firstOrder_twoTermCoefficient_le_operatorCertificate
    {m n : Nat} (A DeltaA : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (Aop AplusOp : Real)
    (hmn : m <= n)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (hb : b ≠ 0)
    (hA : rectOpNorm2Le A Aop)
    (hAplus : rectOpNorm2Le
      (undetAplusOfGramNonsingInv A) AplusOp)
    (hDeltaA : forall i j,
      |DeltaA i j| <= normwiseMatrixBudget Aop i j)
    (hDeltab : forall i,
      |Deltab i| <= normwiseRhsBudget b i) :
    firstOrderTwoTermCoefficient A DeltaA b Deltab <=
      operatorCertificateCoefficient
        m n Aop AplusOp b
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b) := by
  obtain ⟨hm, hn⟩ :=
    dimensions_pos_of_rhs_ne_zero b hmn hb
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Aplus : Fin n -> Fin m -> Real := undetAplusOfGramNonsingInv A
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let z : Fin m -> Real := rectTransposeMulVec Aplus x
  let w : Fin n -> Real := rectTransposeMulVec DeltaA z
  let q : Fin m -> Real :=
    fun i => Deltab i - rectMatMulVec DeltaA x i
  let d : Real := Real.sqrt ((m : Real) * (n : Real))
  let radius : Real := d * Aop
  let p : Real := projectorFactor m n
  have hAop : 0 <= Aop := rectOpNorm2Le_radius_nonneg A hA
  have hAplusOp : 0 <= AplusOp :=
    rectOpNorm2Le_radius_nonneg Aplus hAplus
  have hradius : 0 <= radius :=
    mul_nonneg (Real.sqrt_nonneg _) hAop
  have hp : 0 <= p := by
    simp [p, projectorFactor]
  have hRight : rectMatMul A Aplus = idMatrix m := by
    simpa [Aplus] using
      rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
        A hdet
  have hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A) := by
    simpa [Aplus] using
      undetAplusOfGramNonsingInv_domain_projection_symmetric A
  have hP :
      rectOpNorm2Le (lsAugmentedProjectionBlock Aplus A) p := by
    simpa [p] using
      complement_projector_rectOpNorm2Le
        A Aplus hmn hRight hSym
  have hDeltaOp : rectOpNorm2Le DeltaA radius := by
    simpa [radius, d] using
      matrix_perturbation_rectOpNorm2Le
        DeltaA Aop hAop hDeltaA
  have hDeltaT :
      rectOpNorm2Le (finiteTranspose DeltaA) radius :=
    rectOpNorm2Le_finiteTranspose_of_rectOpNorm2Le
      DeltaA hradius hDeltaOp
  have hAplusT :
      rectOpNorm2Le (finiteTranspose Aplus) AplusOp :=
    rectOpNorm2Le_finiteTranspose_of_rectOpNorm2Le
      Aplus hAplusOp hAplus
  have hz : vecNorm2 z <= AplusOp * vecNorm2 x := by
    simpa [z, finiteTranspose] using! hAplusT x
  have hw : vecNorm2 w <= radius * (AplusOp * vecNorm2 x) := by
    calc
      vecNorm2 w <= radius * vecNorm2 z := by
        simpa [w, finiteTranspose] using! hDeltaT z
      _ <= radius * (AplusOp * vecNorm2 x) :=
        mul_le_mul_of_nonneg_left hz hradius
  have hnull :
      vecNorm2 (nullspaceTerm A DeltaA b) <=
        p * (radius * (AplusOp * vecNorm2 x)) := by
    calc
      vecNorm2 (nullspaceTerm A DeltaA b) =
          vecNorm2
            (rectMatMulVec (lsAugmentedProjectionBlock Aplus A) w) := by
        rfl
      _ <= p * vecNorm2 w := hP w
      _ <= p * (radius * (AplusOp * vecNorm2 x)) :=
        mul_le_mul_of_nonneg_left hw hp
  have hDeltabNorm :
      vecNorm2 Deltab <= Real.sqrt (m : Real) * vecNorm2 b :=
    rhs_perturbation_vecNorm2_le b Deltab hDeltab
  have hDeltaX :
      vecNorm2 (rectMatMulVec DeltaA x) <= radius * vecNorm2 x :=
    hDeltaOp x
  have hq :
      vecNorm2 q <=
        Real.sqrt (m : Real) * vecNorm2 b + radius * vecNorm2 x := by
    calc
      vecNorm2 q =
          vecNorm2 (fun i => Deltab i + (-rectMatMulVec DeltaA x i)) := by
        rfl
      _ <= vecNorm2 Deltab +
          vecNorm2 (fun i => -rectMatMulVec DeltaA x i) :=
        vecNorm2_add_le Deltab (fun i => -rectMatMulVec DeltaA x i)
      _ = vecNorm2 Deltab + vecNorm2 (rectMatMulVec DeltaA x) := by
        rw [vecNorm2_neg]
      _ <= Real.sqrt (m : Real) * vecNorm2 b + radius * vecNorm2 x :=
        add_le_add hDeltabNorm hDeltaX
  have hdata :
      vecNorm2 (dataTerm A DeltaA b Deltab) <=
        AplusOp *
          (Real.sqrt (m : Real) * vecNorm2 b + radius * vecNorm2 x) := by
    calc
      vecNorm2 (dataTerm A DeltaA b Deltab) =
          vecNorm2 (rectMatMulVec Aplus q) := by rfl
      _ <= AplusOp * vecNorm2 q := hAplus q
      _ <= AplusOp *
          (Real.sqrt (m : Real) * vecNorm2 b + radius * vecNorm2 x) :=
        mul_le_mul_of_nonneg_left hq hAplusOp
  simpa [firstOrderTwoTermCoefficient,
    operatorCertificateCoefficient, x, d, radius, p,
    Aplus] using add_le_add hnull hdata

/-- The operator-certificate coefficient collapses to the exact dimension
    factor in the relation, using `||b|| <= Aop ||x||` derived from `A*x = b`. -/
theorem operatorCertificateCoefficient_le_dimensionCoefficient
    {m n : Nat} (A : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (Aop AplusOp kappa : Real)
    (hmn : m <= n) (hb : b ≠ 0)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (hA : rectOpNorm2Le A Aop)
    (hAplus : rectOpNorm2Le
      (undetAplusOfGramNonsingInv A) AplusOp)
    (hkappa : kappa = AplusOp * Aop) :
    operatorCertificateCoefficient
        m n Aop AplusOp b
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b) <=
      dimensionCoefficient m n kappa *
        vecNorm2 (rectMatMulVec (undetAplusOfGramNonsingInv A) b) := by
  obtain ⟨hm, hn⟩ :=
    dimensions_pos_of_rhs_ne_zero b hmn hb
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Aplus : Fin n -> Fin m -> Real := undetAplusOfGramNonsingInv A
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let d : Real := Real.sqrt ((m : Real) * (n : Real))
  let p : Real := projectorFactor m n
  have hAop : 0 <= Aop := rectOpNorm2Le_radius_nonneg A hA
  have hAplusOp : 0 <= AplusOp :=
    rectOpNorm2Le_radius_nonneg Aplus hAplus
  have hRight : rectMatMul A Aplus = idMatrix m := by
    simpa [Aplus] using
      rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
        A hdet
  have hbNorm : vecNorm2 b <= Aop * vecNorm2 x := by
    simpa [x] using
      rhs_norm_le_matrix_op_mul_solution_norm
        A Aplus b Aop hRight hA
  have hn_one : 1 <= n := hn
  have hmprod : m <= m * n := by
    simpa using Nat.mul_le_mul_left m hn_one
  have hsqrt : Real.sqrt (m : Real) <= d := by
    dsimp [d]
    apply Real.sqrt_le_sqrt
    exact_mod_cast hmprod
  have hAopx : 0 <= Aop * vecNorm2 x :=
    mul_nonneg hAop (vecNorm2_nonneg x)
  have hrhs :
      Real.sqrt (m : Real) * vecNorm2 b <=
        d * (Aop * vecNorm2 x) := by
    calc
      Real.sqrt (m : Real) * vecNorm2 b <=
          Real.sqrt (m : Real) * (Aop * vecNorm2 x) :=
        mul_le_mul_of_nonneg_left hbNorm (Real.sqrt_nonneg _)
      _ <= d * (Aop * vecNorm2 x) :=
        mul_le_mul_of_nonneg_right hsqrt hAopx
  have hinner :
      Real.sqrt (m : Real) * vecNorm2 b +
          (d * Aop) * vecNorm2 x <=
        d * (Aop * vecNorm2 x) + d * (Aop * vecNorm2 x) := by
    convert add_le_add hrhs le_rfl using 1
    ring
  have hnat :
      Nat.min 1 (n - m) + 2 = Nat.min 3 (n - m + 2) := by
    by_cases hgap : n - m = 0
    · simp [hgap]
    · have hone : 1 <= n - m := Nat.one_le_iff_ne_zero.mpr hgap
      have hthree : 3 <= n - m + 2 := by omega
      have hmin_one : Nat.min 1 (n - m) = 1 := Nat.min_eq_left hone
      have hmin_three : Nat.min 3 (n - m + 2) = 3 :=
        Nat.min_eq_left hthree
      calc
        Nat.min 1 (n - m) + 2 = 1 + 2 :=
          congrArg (fun t : Nat => t + 2) hmin_one
        _ = 3 := by norm_num
        _ = Nat.min 3 (n - m + 2) := hmin_three.symm
  have hfactor :
      p + 2 = (Nat.min 3 (n - m + 2) : Nat) := by
    dsimp [p, projectorFactor]
    exact_mod_cast hnat
  calc
    operatorCertificateCoefficient
        m n Aop AplusOp b x <=
      p * ((d * Aop) * (AplusOp * vecNorm2 x)) +
        AplusOp *
          (d * (Aop * vecNorm2 x) + d * (Aop * vecNorm2 x)) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left hinner hAplusOp
    _ = (p + 2) * d * (AplusOp * Aop) * vecNorm2 x := by ring
    _ = (Nat.min 3 (n - m + 2) : Nat) * d * kappa * vecNorm2 x := by
      rw [hfactor, hkappa]
    _ = dimensionCoefficient m n kappa * vecNorm2 x := by
      rfl

/-- the exact Euclidean
    first-order two-term coefficient is bounded by the printed normwise
    coefficient, derived from the supplied operator certificates. -/
theorem firstOrder_twoTermCoefficient_le
    {m n : Nat} (A DeltaA : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (Aop AplusOp kappa : Real)
    (hmn : m <= n)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (hb : b ≠ 0)
    (hA : rectOpNorm2Le A Aop)
    (hAplus : rectOpNorm2Le
      (undetAplusOfGramNonsingInv A) AplusOp)
    (hkappa : kappa = AplusOp * Aop)
    (hDeltaA : forall i j,
      |DeltaA i j| <= normwiseMatrixBudget Aop i j)
    (hDeltab : forall i,
      |Deltab i| <= normwiseRhsBudget b i) :
    firstOrderTwoTermCoefficient A DeltaA b Deltab <=
      dimensionCoefficient m n kappa *
        vecNorm2 (rectMatMulVec (undetAplusOfGramNonsingInv A) b) :=
  (firstOrder_twoTermCoefficient_le_operatorCertificate
      A DeltaA b Deltab Aop AplusOp hmn hdet hb hA hAplus
      hDeltaA hDeltab).trans
    (operatorCertificateCoefficient_le_dimensionCoefficient
      A b Aop AplusOp kappa hmn hb hdet hA hAplus hkappa)

/-- Numerator form of the Euclidean first-order part of the relation. -/
theorem firstOrder_numerator_le
    {m n : Nat} (A DeltaA : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (Aop AplusOp kappa : Real)
    (hmn : m <= n)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (hb : b ≠ 0)
    (hA : rectOpNorm2Le A Aop)
    (hAplus : rectOpNorm2Le
      (undetAplusOfGramNonsingInv A) AplusOp)
    (hkappa : kappa = AplusOp * Aop)
    (hDeltaA : forall i j,
      |DeltaA i j| <= normwiseMatrixBudget Aop i j)
    (hDeltab : forall i,
      |Deltab i| <= normwiseRhsBudget b i) :
    vecNorm2
        (seminormalConditionTransferFirstOrder A DeltaA b Deltab
          (undetGramNonsingInv A)) <=
      dimensionCoefficient m n kappa *
        vecNorm2 (rectMatMulVec (undetAplusOfGramNonsingInv A) b) :=
  (firstOrder_norm_le_twoTermCoefficient
      A DeltaA b Deltab hdet).trans
    (firstOrder_twoTermCoefficient_le
      A DeltaA b Deltab Aop AplusOp kappa hmn hdet hb hA hAplus
      hkappa hDeltaA hDeltab)































/-- Relative first-order form of source. -/
theorem relative_firstOrder
    {m n : Nat} (A DeltaA : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (Aop AplusOp kappa eps : Real)
    (hmn : m <= n)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (hb : b ≠ 0)
    (hA : rectOpNorm2Le A Aop)
    (hAplus : rectOpNorm2Le
      (undetAplusOfGramNonsingInv A) AplusOp)
    (hkappa : kappa = AplusOp * Aop)
    (hDeltaA : forall i j,
      |DeltaA i j| <= normwiseMatrixBudget Aop i j)
    (hDeltab : forall i,
      |Deltab i| <= normwiseRhsBudget b i) :
    vecNorm2
        (fun j => eps *
          seminormalConditionTransferFirstOrder A DeltaA b Deltab
            (undetGramNonsingInv A) j) /
        vecNorm2
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b) <=
      |eps| * dimensionCoefficient m n kappa := by
  let x : Fin n -> Real :=
    rectMatMulVec (undetAplusOfGramNonsingInv A) b
  let firstOrder : Fin n -> Real :=
    seminormalConditionTransferFirstOrder A DeltaA b Deltab
      (undetGramNonsingInv A)
  let K : Real := dimensionCoefficient m n kappa
  have hxpos : 0 < vecNorm2 x := by
    simpa [x] using base_solution_norm_pos A b hdet hb
  have hfirst : vecNorm2 firstOrder <= K * vecNorm2 x := by
    simpa [firstOrder, K, x] using
      firstOrder_numerator_le
        A DeltaA b Deltab Aop AplusOp kappa hmn hdet hb hA hAplus
        hkappa hDeltaA hDeltab
  have hscaled :
      vecNorm2 (fun j => eps * firstOrder j) <=
        |eps| * (K * vecNorm2 x) := by
    rw [vecNorm2_smul]
    exact mul_le_mul_of_nonneg_left hfirst (abs_nonneg eps)
  change vecNorm2 (fun j => eps * firstOrder j) / vecNorm2 x <=
    |eps| * K
  calc
    vecNorm2 (fun j => eps * firstOrder j) / vecNorm2 x <=
        (|eps| * (K * vecNorm2 x)) / vecNorm2 x :=
      div_le_div_of_nonneg_right hscaled hxpos.le
    _ = |eps| * K := by
      field_simp [ne_of_gt hxpos]







/--  with the exact finite endpoint. Perturbed
    Gram nonsingularity is derived from the imported rank-stability theorem;
    the final term is the explicit `|eps|^2*C/||x||_2` remainder. -/
theorem normwiseLeastSquaresRelative_bound_with_fixed_radius_remainder
    {m n : Nat} (A DeltaA : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (Aop AplusOp kappa : Real)
    (rho beta eps : Real) (hmn : m <= n)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (hb : b ≠ 0)
    (hA : rectOpNorm2Le A Aop)
    (hAplus : rectOpNorm2Le
      (undetAplusOfGramNonsingInv A) AplusOp)
    (hkappa : kappa = AplusOp * Aop)
    (hDeltaA : forall i j,
      |DeltaA i j| <= normwiseMatrixBudget Aop i j)
    (hDeltab : forall i,
      |Deltab i| <= normwiseRhsBudget b i)
    (hsmall : rankStabilityRadius m n eps kappa < 1)
    (hrho : 0 <= rho) (hbeta : 0 <= beta) (heps : |eps| <= rho)
    (hG_eps_inv :
      frobNorm
        (undetGramNonsingInv
          (seminormalConditionTransferScaledMatrix A DeltaA eps)) <= beta) :
    vecNorm2
        (fun j =>
          perturbedSolution A DeltaA b Deltab
                (undetGramNonsingInv
                  (seminormalConditionTransferScaledMatrix A DeltaA eps)) eps j -
            baseSolution A b
              (undetGramNonsingInv A) j) /
        vecNorm2
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b) <=
      |eps| * dimensionCoefficient m n kappa +
        (|eps| ^ 2 *
            fixedRadiusCoefficient
              A DeltaA b Deltab (undetGramNonsingInv A) rho beta) /
          vecNorm2
            (rectMatMulVec (undetAplusOfGramNonsingInv A) b) := by
  obtain ⟨hm, hn⟩ :=
    dimensions_pos_of_rhs_ne_zero b hmn hb
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Aplus : Fin n -> Fin m -> Real := undetAplusOfGramNonsingInv A
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let d : Real := Real.sqrt ((m : Real) * (n : Real))
  let matrixRadius : Real := d * Aop
  let rankRadius : Real := rankStabilityRadius m n eps kappa
  let firstOrder : Fin n -> Real :=
    seminormalConditionTransferFirstOrder A DeltaA b Deltab
      (undetGramNonsingInv A)
  let remainder : Fin n -> Real :=
    exactRemainder A DeltaA b Deltab
      (undetGramNonsingInv A)
      (undetGramNonsingInv
        (seminormalConditionTransferScaledMatrix A DeltaA eps)) eps
  let K : Real := dimensionCoefficient m n kappa
  let C : Real := fixedRadiusCoefficient
    A DeltaA b Deltab (undetGramNonsingInv A) rho beta
  have hAop : 0 <= Aop := rectOpNorm2Le_radius_nonneg A hA
  have hAplusOp : 0 <= AplusOp :=
    rectOpNorm2Le_radius_nonneg Aplus hAplus
  have hmatrixRadius : 0 <= matrixRadius :=
    mul_nonneg (Real.sqrt_nonneg _) hAop
  have hDeltaOp : rectOpNorm2Le DeltaA matrixRadius := by
    simpa [matrixRadius, d] using
      matrix_perturbation_rectOpNorm2Le
        DeltaA Aop hAop hDeltaA
  have hScaledDelta :
      rectOpNorm2Le (fun i j => eps * DeltaA i j)
        (|eps| * matrixRadius) :=
    normwiseLeastSquaresRectOpNorm2Le_const_mul_abs
      DeltaA eps matrixRadius hDeltaOp
  have hProduct0 :
      rectOpNorm2Le
        (rectMatMul Aplus (fun i j => eps * DeltaA i j))
        (AplusOp * (|eps| * matrixRadius)) :=
    rectOpNorm2Le_rectMatMul Aplus (fun i j => eps * DeltaA i j)
      hAplusOp hAplus hScaledDelta
  have hProduct :
      rectOpNorm2Le
        (rectMatMul Aplus (fun i j => eps * DeltaA i j)) rankRadius := by
    convert hProduct0 using 1
    simp only [rankRadius, rankStabilityRadius,
      matrixRadius, d, hkappa]
    ring
  have hrankRadius : 0 <= rankRadius := by
    have hkappaNonneg : 0 <= kappa := by
      rw [hkappa]
      exact mul_nonneg hAplusOp hAop
    exact mul_nonneg
      (mul_nonneg (abs_nonneg eps) (Real.sqrt_nonneg _)) hkappaNonneg
  have hdet_eps0 :=
    perturbed_gram_det_ne_zero_of_gram_det_ne_zero
      A (fun i j => eps * DeltaA i j) hdet hProduct
        hrankRadius (by simpa [rankRadius] using hsmall)
  have hdet_eps :
      Matrix.det
        (rectGram (seminormalConditionTransferScaledMatrix A DeltaA eps) :
          Matrix (Fin m) (Fin m) Real) ≠ 0 := by
    simpa [seminormalConditionTransferScaledMatrix] using! hdet_eps0
  have hxpos : 0 < vecNorm2 x := by
    simpa [x, Aplus] using
      base_solution_norm_pos A b hdet hb
  have hfirst :
      vecNorm2 (fun j => eps * firstOrder j) / vecNorm2 x <=
        |eps| * K := by
    simpa [firstOrder, x, Aplus, K] using
      relative_firstOrder
        A DeltaA b Deltab Aop AplusOp kappa eps hmn hdet hb hA hAplus
        hkappa hDeltaA hDeltab
  have hrem : vecNorm2 remainder <= |eps| ^ 2 * C := by
    simpa [remainder, C] using
      exactRemainder_vecNorm2_le_fixed_radius
        A DeltaA b Deltab (undetGramNonsingInv A)
        (undetGramNonsingInv
          (seminormalConditionTransferScaledMatrix A DeltaA eps))
        rho beta eps hrho hbeta heps hG_eps_inv
  have hExpansion :
      (fun j =>
        perturbedSolution A DeltaA b Deltab
              (undetGramNonsingInv
                (seminormalConditionTransferScaledMatrix A DeltaA eps)) eps j -
          baseSolution A b
            (undetGramNonsingInv A) j) =
        fun j => eps * firstOrder j + remainder j := by
    simpa [firstOrder, remainder] using
      exact_expansion_of_gram_det_ne_zero
        A DeltaA b Deltab eps hdet hdet_eps
  rw [hExpansion]
  change vecNorm2 (fun j => eps * firstOrder j + remainder j) /
      vecNorm2 x <= |eps| * K + (|eps| ^ 2 * C) / vecNorm2 x
  calc
    vecNorm2 (fun j => eps * firstOrder j + remainder j) / vecNorm2 x <=
        (vecNorm2 (fun j => eps * firstOrder j) + vecNorm2 remainder) /
          vecNorm2 x :=
      div_le_div_of_nonneg_right
        (vecNorm2_add_le (fun j => eps * firstOrder j) remainder) hxpos.le
    _ = vecNorm2 (fun j => eps * firstOrder j) / vecNorm2 x +
        vecNorm2 remainder / vecNorm2 x := by ring
    _ <= |eps| * K + (|eps| ^ 2 * C) / vecNorm2 x :=
      add_le_add hfirst (div_le_div_of_nonneg_right hrem hxpos.le)

/-- Canonical first-order numerator form of. Unlike the
    certificate-level theorem above, all three scalar parameters are fixed to
    exact rectangular operator norms, so the coefficient is the source
    `kappa_2(A)` rather than an arbitrary upper certificate. -/
theorem firstOrder_numerator_le_canonical
    {m n : Nat} (A DeltaA : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (hmn : m <= n)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (hb : b ≠ 0)
    (hDeltaA : forall i j,
      |DeltaA i j| <=
        normwiseMatrixBudget
          (RectOpNorm2 A) i j)
    (hDeltab : forall i,
      |Deltab i| <= normwiseRhsBudget b i) :
    vecNorm2
        (seminormalConditionTransferFirstOrder A DeltaA b Deltab
          (undetGramNonsingInv A)) <=
      dimensionCoefficient m n
          (normwiseLeastSquaresKappa2 A) *
        vecNorm2
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b) := by
  let Aplus : Fin n -> Fin m -> Real := undetAplusOfGramNonsingInv A
  let Aop : Real := RectOpNorm2 A
  let AplusOp : Real := RectOpNorm2 Aplus
  have hA : rectOpNorm2Le A Aop := by
    simpa [Aop] using rectOpNorm2Le_exact A
  have hAplus : rectOpNorm2Le Aplus AplusOp := by
    simpa [AplusOp] using rectOpNorm2Le_exact Aplus
  have hkappa : normwiseLeastSquaresKappa2 A = AplusOp * Aop := by
    simp [normwiseLeastSquaresKappa2, RectKappa2With,
      Aplus, Aop, AplusOp, mul_comm]
  simpa [Aplus, Aop, AplusOp] using
    (firstOrder_numerator_le
      A DeltaA b Deltab Aop AplusOp (normwiseLeastSquaresKappa2 A)
      hmn hdet hb hA hAplus hkappa hDeltaA hDeltab)

/-- in its literal asymptotic
    form with exact rectangular `kappa_2(A)`.  The returned remainder is the
    normalized exact remainder from the relation and is proved `O(t^2)` on a derived
    full-row-rank neighborhood. -/
theorem normwiseLeastSquaresRelative_asymptotic_bound
    {m n : Nat} (A DeltaA : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (hmn : m <= n)
    (hdet : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (hb : b ≠ 0)
    (hDeltaA : forall i j,
      |DeltaA i j| <=
        normwiseMatrixBudget
          (RectOpNorm2 A) i j)
    (hDeltab : forall i,
      |Deltab i| <= normwiseRhsBudget b i) :
    let x := rectMatMulVec (undetAplusOfGramNonsingInv A) b
    let E := normwiseMatrixBudget (RectOpNorm2 A)
    let K := dimensionCoefficient m n
      (normwiseLeastSquaresKappa2 A)
    let remainderRatio : Real -> Real := fun t =>
      vecNorm2
          (exactRemainder A DeltaA b Deltab
            (undetGramNonsingInv A)
            (undetGramNonsingInv
              (seminormalConditionTransferScaledMatrix A DeltaA t)) t) /
        vecNorm2 x
    And
      (remainderRatio =O[nhds 0] (fun t : Real => t ^ 2))
      (forall t,
        abs t <= PerturbationDirectionRadius A DeltaA E ->
        vecNorm2
            (fun j =>
              perturbedSolution A DeltaA b Deltab
                    (undetGramNonsingInv
                      (seminormalConditionTransferScaledMatrix A DeltaA t)) t j -
                baseSolution A b
                  (undetGramNonsingInv A) j) /
            vecNorm2 x <=
          abs t * K + remainderRatio t) := by
  dsimp only
  let E : Fin m -> Fin n -> Real :=
    normwiseMatrixBudget (RectOpNorm2 A)
  let K : Real := dimensionCoefficient m n
    (normwiseLeastSquaresKappa2 A)
  have hm : 0 < m := row_dimension_pos_of_rhs_ne_zero b hb
  have hE : forall i j, 0 <= E i j := by
    intro i j
    simpa [E, normwiseMatrixBudget] using
      RectOpNorm2_nonneg A
  have hxpos :
      0 < vecNorm2
        (rectMatMulVec (undetAplusOfGramNonsingInv A) b) :=
    base_solution_norm_pos A b hdet hb
  have hfirst :
      vecNorm2
          (seminormalConditionTransferFirstOrder A DeltaA b Deltab
            (undetGramNonsingInv A)) <=
        K * vecNorm2
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b) := by
    simpa [K] using
      (firstOrder_numerator_le_canonical
        A DeltaA b Deltab hmn hdet hb hDeltaA hDeltab)
  simpa [E, K] using
    (euclidean_relative_asymptotic_bound_of_firstOrder_bound
      A DeltaA E b Deltab K hm hdet hE
      (by simpa [E] using hDeltaA) hxpos hfirst)

end NumStability
