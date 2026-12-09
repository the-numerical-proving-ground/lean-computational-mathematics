import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Perturbation.Radius.Core
import ComputationalMathematics.Source.LeastSquares.Underdetermined.ConditionTransfer.ConditionTransfer

/-!
# Condition Transfer

Historical W04 compatibility facade retaining the exact private reverse closure.
-/

--
-- Fixed-radius transfer of the SNE componentwise condition expression.



namespace NumStability

open scoped BigOperators

/-!
# Fixed-radius SNE condition transfer

This file records the honest local transfer needed after the nearby-system
analysis.  Write `B(theta) = A + theta D`.  A radius-independent envelope
`beta` for the perturbed Gram inverses makes the exact inverse-difference
identity from the relation uniform on `0 <= theta <= rho`.  Consequently both the
pseudoinverse and

`cond2(B(theta)) * ||B(theta)^+ b||_2`

differ from their base values by at most `theta` times explicit coefficients.
No hypothesis equivalent to the desired condition transfer is assumed.
-/


























































































































































































































































































































































































































































































































































































































































/-- The automatically derived direction radius discharges every inverse and
inverse-envelope hypothesis in the dual-vector transfer theorem. -/
theorem sne_dual_solution_difference_vecNorm2_le_direction_radius
    {m n : Nat} (A D E : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (theta : Real)
    (hm : 0 < m)
    (hdet : Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (htheta : 0 <= theta)
    (hE : forall i j, 0 <= E i j)
    (hD : forall i j, |D i j| <= E i j)
    (htheta_radius : theta <= PerturbationDirectionRadius A D E) :
    let G := undetGramNonsingInv A
    let Gtheta :=
      undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D theta)
    vecNorm2
        (fun i => matMulVec m Gtheta b i - matMulVec m G b i) <=
      theta *
        (inverseDifferenceCoefficient A D G
            (PerturbationDirectionRadius A D E)
            (PerturbationGramInverseBound A) * vecNorm2 b) := by
  dsimp only
  let radius := PerturbationDirectionRadius A D E
  let beta := PerturbationGramInverseBound A
  let G := undetGramNonsingInv A
  let Gtheta :=
    undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D theta)
  have hcert :=
    fixed_radius_certificates_of_direction_envelope
      A D E hm hdet hE hD
  have htheta_abs : |theta| <= radius := by
    simpa [abs_of_nonneg htheta, radius] using htheta_radius
  have hthetaCert := hcert.2.2 theta htheta_abs
  have hG : IsInverse m (rectGram A) G := by
    simpa [G, undetGramNonsingInv] using
      isInverse_nonsingInv_of_det_ne_zero m (rectGram A) hdet
  have hGtheta : IsInverse m
      (rectGram (seminormalConditionTransferScaledMatrix A D theta)) Gtheta := by
    simpa [Gtheta, undetGramNonsingInv] using
      isInverse_nonsingInv_of_det_ne_zero m
        (rectGram (seminormalConditionTransferScaledMatrix A D theta)) hthetaCert.1
  simpa [G, Gtheta, radius, beta] using
    sne_dual_solution_difference_vecNorm2_le_fixed_radius
      A D b G Gtheta radius beta theta hcert.1.le hcert.2.1
        htheta htheta_radius hG hGtheta hthetaCert.2

/-- Direction-radius wrapper for the exact minimum-norm solution difference. -/
theorem sne_primal_solution_difference_vecNorm2_le_direction_radius
    {m n : Nat} (A D E : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (theta : Real)
    (hm : 0 < m)
    (hdet : Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (htheta : 0 <= theta)
    (hE : forall i j, 0 <= E i j)
    (hD : forall i j, |D i j| <= E i j)
    (htheta_radius : theta <= PerturbationDirectionRadius A D E) :
    let G := undetGramNonsingInv A
    let Gtheta :=
      undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D theta)
    vecNorm2 (fun j =>
        rectMatMulVec
            (undetAplusOfGramInv
              (seminormalConditionTransferScaledMatrix A D theta) Gtheta) b j -
          rectMatMulVec (undetAplusOfGramInv A G) b j) <=
      theta *
        (SNEPseudoinverseDifferenceCoefficient A D G
          (PerturbationDirectionRadius A D E)
          (PerturbationGramInverseBound A) * vecNorm2 b) := by
  dsimp only
  let radius := PerturbationDirectionRadius A D E
  let beta := PerturbationGramInverseBound A
  let G := undetGramNonsingInv A
  let Gtheta :=
    undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D theta)
  have hcert :=
    fixed_radius_certificates_of_direction_envelope
      A D E hm hdet hE hD
  have htheta_abs : |theta| <= radius := by
    simpa [abs_of_nonneg htheta, radius] using htheta_radius
  have hthetaCert := hcert.2.2 theta htheta_abs
  have hG : IsInverse m (rectGram A) G := by
    simpa [G, undetGramNonsingInv] using
      isInverse_nonsingInv_of_det_ne_zero m (rectGram A) hdet
  have hGtheta : IsInverse m
      (rectGram (seminormalConditionTransferScaledMatrix A D theta)) Gtheta := by
    simpa [Gtheta, undetGramNonsingInv] using
      isInverse_nonsingInv_of_det_ne_zero m
        (rectGram (seminormalConditionTransferScaledMatrix A D theta)) hthetaCert.1
  simpa [G, Gtheta, radius, beta] using
    sne_primal_solution_difference_vecNorm2_le_fixed_radius
      A D b G Gtheta radius beta theta hcert.1.le hcert.2.1
        htheta htheta_radius hG hGtheta hthetaCert.2

/-- Direction-radius wrapper for the complete source condition-product
transfer. -/
theorem sne_cond2_mul_solution_norm_le_direction_radius
    {m n : Nat} (A D E : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (theta : Real)
    (hm : 0 < m)
    (hdet : Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0)
    (htheta : 0 <= theta)
    (hE : forall i j, 0 <= E i j)
    (hD : forall i j, |D i j| <= E i j)
    (htheta_radius : theta <= PerturbationDirectionRadius A D E) :
    let G := undetGramNonsingInv A
    let Gtheta :=
      undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D theta)
    underdeterminedCond2With
          (seminormalConditionTransferScaledMatrix A D theta)
          (undetAplusOfGramInv
            (seminormalConditionTransferScaledMatrix A D theta) Gtheta) *
        vecNorm2
          (rectMatMulVec
            (undetAplusOfGramInv
              (seminormalConditionTransferScaledMatrix A D theta) Gtheta) b) <=
      underdeterminedCond2With A (undetAplusOfGramInv A G) *
          vecNorm2 (rectMatMulVec (undetAplusOfGramInv A G) b) +
        theta * SNEConditionTransferCoefficient A D b G
          (PerturbationDirectionRadius A D E)
          (PerturbationGramInverseBound A) := by
  dsimp only
  let radius := PerturbationDirectionRadius A D E
  let beta := PerturbationGramInverseBound A
  let G := undetGramNonsingInv A
  let Gtheta :=
    undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D theta)
  have hcert :=
    fixed_radius_certificates_of_direction_envelope
      A D E hm hdet hE hD
  have htheta_abs : |theta| <= radius := by
    simpa [abs_of_nonneg htheta, radius] using htheta_radius
  have hthetaCert := hcert.2.2 theta htheta_abs
  have hG : IsInverse m (rectGram A) G := by
    simpa [G, undetGramNonsingInv] using
      isInverse_nonsingInv_of_det_ne_zero m (rectGram A) hdet
  have hGtheta : IsInverse m
      (rectGram (seminormalConditionTransferScaledMatrix A D theta)) Gtheta := by
    simpa [Gtheta, undetGramNonsingInv] using
      isInverse_nonsingInv_of_det_ne_zero m
        (rectGram (seminormalConditionTransferScaledMatrix A D theta)) hthetaCert.1
  simpa [G, Gtheta, radius, beta] using
    sne_cond2_mul_solution_norm_le_fixed_radius
      A D b G Gtheta radius beta theta hcert.1.le hcert.2.1
        htheta htheta_radius hG hGtheta hthetaCert.2

end NumStability
