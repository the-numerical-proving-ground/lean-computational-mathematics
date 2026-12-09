import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Conditioning.Componentwise.Radius
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Perturbation.Componentwise.Radius
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Perturbation.FixedRadius.Radius
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Perturbation.Bounds.Core
import ComputationalMathematics.Source.LeastSquares.Underdetermined.ComponentwiseSensitivity.ComponentwisePerturbation.Radius

/-!
# Radius

Historical W04 compatibility facade retaining the exact private reverse closure.
-/

--
-- A derived fixed-radius neighborhood for and.



namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius
































































































private theorem PerturbationRadius_mul_max_le_half {m n : Nat}
    (A E : Fin m -> Fin n -> Real) (q : Real) (hq : 0 <= q) :
    PerturbationRadius A E q *
        max q (PerturbationGramSensitivity A E) <=
      (1 / 2 : Real) := by
  let s : Real := PerturbationGramSensitivity A E
  let M : Real := max q s
  have hM : 0 <= M := by
    exact hq.trans (le_max_left q s)
  have hden : 0 < 2 * (1 + M) :=
    mul_pos (by norm_num) (by linarith)
  have hfrac : M / (2 * (1 + M)) <= (1 / 2 : Real) := by
    apply (div_le_iff₀ hden).2
    nlinarith
  change (1 / (2 * (1 + M))) * M <= (1 / 2 : Real)
  simpa [div_eq_mul_inv, mul_comm] using hfrac






























/-- At the derived radius the printed pseudoinverse-product envelope is at
    most one half. -/
theorem PerturbationRadius_mul_product_le_half {m n : Nat}
    (A E : Fin m -> Fin n -> Real) (q : Real) (hq : 0 <= q) :
    PerturbationRadius A E q * q <= (1 / 2 : Real) := by
  have hrho : 0 <= PerturbationRadius A E q :=
    (PerturbationRadius_pos A E q hq).le
  calc
    PerturbationRadius A E q * q <=
        PerturbationRadius A E q *
          max q (PerturbationGramSensitivity A E) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hrho
    _ <= (1 / 2 : Real) :=
      PerturbationRadius_mul_max_le_half A E q hq

/-- At the same radius the Gram contraction is at most one half. -/
theorem PerturbationRadius_mul_gramSensitivity_le_half {m n : Nat}
    (A E : Fin m -> Fin n -> Real) (q : Real) (hq : 0 <= q) :
    PerturbationRadius A E q *
        PerturbationGramSensitivity A E <=
      (1 / 2 : Real) := by
  have hrho : 0 <= PerturbationRadius A E q :=
    (PerturbationRadius_pos A E q hq).le
  calc
    PerturbationRadius A E q *
        PerturbationGramSensitivity A E <=
      PerturbationRadius A E q *
        max q (PerturbationGramSensitivity A E) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hrho
    _ <= (1 / 2 : Real) :=
      PerturbationRadius_mul_max_le_half A E q hq































































































/-- Inside the derived radius, the printed contraction
    `norm (A^+ (t D)) < 1` follows from a fixed operator envelope for
    `A^+ D`. -/
theorem scaled_product_contraction_of_radius
    {m n : Nat} (A D E : Fin m -> Fin n -> Real) (q t : Real)
    (hq : 0 <= q)
    (hProduct :
      rectOpNorm2Le
        (rectMatMul (undetAplusOfGramNonsingInv A) D) q)
    (ht : abs t <= PerturbationRadius A E q) :
    rectOpNorm2Le
        (rectMatMul (undetAplusOfGramNonsingInv A)
          (fun i j => t * D i j))
        (abs t * q) /\
      abs t * q < 1 := by
  have hhalf : abs t * q <= (1 / 2 : Real) :=
    (mul_le_mul_of_nonneg_right ht hq).trans
      (PerturbationRadius_mul_product_le_half A E q hq)
  constructor
  · exact scaled_pseudoinverse_product_rectOpNorm2Le
      A D t q hProduct
  · exact hhalf.trans_lt (by norm_num)

/-- Full row rank is preserved throughout the derived signed radius. -/
theorem scaled_gram_det_ne_zero_of_radius
    {m n : Nat} (A D E : Fin m -> Fin n -> Real) (q t : Real)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hq : 0 <= q)
    (hProduct :
      rectOpNorm2Le
        (rectMatMul (undetAplusOfGramNonsingInv A) D) q)
    (ht : abs t <= PerturbationRadius A E q) :
    Not
      (Matrix.det
        (rectGram (seminormalConditionTransferScaledMatrix A D t) :
          Matrix (Fin m) (Fin m) Real) = 0) := by
  have hcontract :=
    scaled_product_contraction_of_radius
      A D E q t hq hProduct ht
  simpa only [seminormalConditionTransferScaledMatrix] using!
    perturbed_gram_det_ne_zero_of_gram_det_ne_zero
      A (fun i j => t * D i j) hdet hcontract.1
      (mul_nonneg (abs_nonneg t) hq) hcontract.2

/-- The perturbed Gram inverse has one Frobenius bound for every signed
    parameter in the derived radius. -/
theorem scaled_gramInverse_frobNorm_le_of_radius
    {m n : Nat} (A D E : Fin m -> Fin n -> Real) (q t : Real)
    (hm : 0 < m)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hq : 0 <= q)
    (hE : forall i j, 0 <= E i j)
    (hD : forall i j, abs (D i j) <= E i j)
    (ht : abs t <= PerturbationRadius A E q) :
    frobNorm
        (undetGramNonsingInv
          (seminormalConditionTransferScaledMatrix A D t)) <=
      PerturbationGramInverseBound A := by
  let eta : Real := abs t
  let Delta : Fin m -> Fin n -> Real := fun i j => t * D i j
  let F : Fin m -> Fin m -> Real :=
    PerturbationGramEnvelope A E
  let G : Fin m -> Fin m -> Real := undetGramNonsingInv A
  let s : Real := PerturbationGramSensitivity A E
  let c : Real := eta * s
  have heta : 0 <= eta := by
    simp [eta]
  have heta_rho : eta <= PerturbationRadius A E q := by
    simpa [eta] using ht
  have heta_one : eta <= 1 :=
    heta_rho.trans (PerturbationRadius_le_one A E q hq)
  have hDelta : forall i j, abs (Delta i j) <= eta * E i j := by
    intro i j
    calc
      abs (Delta i j) = eta * abs (D i j) := by
        simp [Delta, eta, abs_mul]
      _ <= eta * E i j :=
        mul_le_mul_of_nonneg_left (hD i j) heta
  have hF : forall i j, 0 <= F i j := by
    simpa [F, PerturbationGramEnvelope] using
      (undetGramPerturbationComponentBudget_nonneg A E
        (eps := (1 : Real)) (by norm_num) hE)
  have hBudget : forall i j,
      undetGramPerturbationComponentBudget A E eta i j <= F i j := by
    intro i j
    simpa [F, PerturbationGramEnvelope] using
      (undetGramPerturbationComponentBudget_mono
        A E (r := eta) (s := (1 : Real)) hE heta_one i j)
  have hDeltaG : forall i j,
      abs (undetGramPerturbation A Delta i j) <= eta * F i j := by
    intro i j
    calc
      abs (undetGramPerturbation A Delta i j) <=
          eta * undetGramPerturbationComponentBudget A E eta i j :=
        undetGramPerturbation_abs_le_componentBudget
          A Delta E heta hE hDelta i j
      _ <= eta * F i j :=
        mul_le_mul_of_nonneg_left (hBudget i j) heta
  have hs : 0 <= s := by
    simpa [s] using PerturbationGramSensitivity_nonneg A E
  have hc : 0 <= c := mul_nonneg heta hs
  have hc_half : c <= (1 / 2 : Real) := by
    calc
      c = eta * PerturbationGramSensitivity A E := by
        rfl
      _ <= PerturbationRadius A E q *
          PerturbationGramSensitivity A E :=
        mul_le_mul_of_nonneg_right heta_rho
          (PerturbationGramSensitivity_nonneg A E)
      _ <= (1 / 2 : Real) :=
        PerturbationRadius_mul_gramSensitivity_le_half A E q hq
  have hc_lt : c < 1 := hc_half.trans_lt (by norm_num)
  have hLeft : IsLeftInverse m (rectGram A) G := by
    simpa [G, undetGramNonsingInv] using
      (isInverse_nonsingInv_of_det_ne_zero m (rectGram A) hdet).1
  have hbound :
      infNormBound m
        (absMatrix m
          (matMul m G (undetGramPerturbation A Delta))) c := by
    simpa [c, s, F, G, PerturbationGramSensitivity,
      PerturbationGramEnvelope] using
      gram_left_product_infNormBound_of_componentwise_gram_bound
        A Delta G F eta heta hF hDeltaG
  have hInvEq :
      undetGramNonsingInv (fun i j => A i j + Delta i j) =
        perturbedInverseCandidate m G
          (undetGramPerturbation A Delta) :=
    perturbed_gram_nonsingInv_eq_candidate_of_abs_left_product_bound
      hm A Delta G c hc hc_lt hLeft hbound
  have hCandidate :
      frobNorm
          (perturbedInverseCandidate m G
            (undetGramPerturbation A Delta)) <=
        Real.sqrt ((m : Real) * (m : Real)) *
          (((m : Real) * 2) * infNorm G) :=
    candidate_frobNorm_bound_of_half_radius
      hm G (undetGramPerturbation A Delta) c hc hc_half hbound
  have hscaled :
      seminormalConditionTransferScaledMatrix A D t =
        fun i j => A i j + Delta i j := by
    rfl
  rw [hscaled, hInvEq]
  simpa [PerturbationGramInverseBound, G] using hCandidate

/-- A single fixed operator envelope and entrywise direction envelope produce
    all local determinant and inverse certificates needed by finite-error
    perturbation theorems. -/
theorem fixed_radius_certificates_of_product_and_entrywise_envelopes
    {m n : Nat} (A D E : Fin m -> Fin n -> Real) (q : Real)
    (hm : 0 < m)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hq : 0 <= q)
    (hE : forall i j, 0 <= E i j)
    (hD : forall i j, abs (D i j) <= E i j)
    (hProduct :
      rectOpNorm2Le
        (rectMatMul (undetAplusOfGramNonsingInv A) D) q) :
    0 < PerturbationRadius A E q /\
      0 <= PerturbationGramInverseBound A /\
      forall t, abs t <= PerturbationRadius A E q ->
        Not
            (Matrix.det
              (rectGram (seminormalConditionTransferScaledMatrix A D t) :
                Matrix (Fin m) (Fin m) Real) = 0) /\
          frobNorm
              (undetGramNonsingInv
                (seminormalConditionTransferScaledMatrix A D t)) <=
            PerturbationGramInverseBound A := by
  constructor
  · exact PerturbationRadius_pos A E q hq
  constructor
  · exact PerturbationGramInverseBound_nonneg A
  · intro t ht
    constructor
    · exact scaled_gram_det_ne_zero_of_radius
        A D E q t hdet hq hProduct ht
    · exact scaled_gramInverse_frobNorm_le_of_radius
        A D E q t hm hdet hq hE hD ht

/-- The canonical Frobenius product certificate removes even the local
    operator-envelope premise for a single normalized direction. -/
theorem fixed_radius_certificates_of_direction_envelope
    {m n : Nat} (A D E : Fin m -> Fin n -> Real)
    (hm : 0 < m)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hE : forall i j, 0 <= E i j)
    (hD : forall i j, abs (D i j) <= E i j) :
    0 < PerturbationDirectionRadius A D E /\
      0 <= PerturbationGramInverseBound A /\
      forall t, abs t <= PerturbationDirectionRadius A D E ->
        Not
            (Matrix.det
              (rectGram (seminormalConditionTransferScaledMatrix A D t) :
                Matrix (Fin m) (Fin m) Real) = 0) /\
          frobNorm
              (undetGramNonsingInv
                (seminormalConditionTransferScaledMatrix A D t)) <=
            PerturbationGramInverseBound A := by
  simpa [PerturbationDirectionRadius] using
    (fixed_radius_certificates_of_product_and_entrywise_envelopes
      A D E (PerturbationDirectionProductBound A D)
      hm hdet (frobNorm_nonneg _) hE hD
      (PerturbationDirectionProduct_rectOpNorm2Le A D))
























































/-- One fixed entrywise and pseudoinverse-product envelope controls every
    member of a perturbation family.  This is the adapter for downstream
    bounds whose normalized direction is selected existentially. -/
theorem fixed_radius_certificates_of_family_entrywise_envelope
    {iota : Type*} {m n : Nat}
    (A E : Fin m -> Fin n -> Real)
    (D : iota -> Fin m -> Fin n -> Real) (q : Real)
    (hm : 0 < m)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hq : 0 <= q)
    (hE : forall i j, 0 <= E i j)
    (hD : forall a i j, abs (D a i j) <= E i j)
    (hProduct : forall a,
      rectOpNorm2Le
        (rectMatMul (undetAplusOfGramNonsingInv A) (D a)) q) :
    0 < PerturbationRadius A E q /\
      0 <= PerturbationGramInverseBound A /\
      forall a t, abs t <= PerturbationRadius A E q ->
        Not
            (Matrix.det
              (rectGram (seminormalConditionTransferScaledMatrix A (D a) t) :
                Matrix (Fin m) (Fin m) Real) = 0) /\
          frobNorm
              (undetGramNonsingInv
                (seminormalConditionTransferScaledMatrix A (D a) t)) <=
            PerturbationGramInverseBound A := by
  constructor
  · exact PerturbationRadius_pos A E q hq
  constructor
  · exact PerturbationGramInverseBound_nonneg A
  · intro a t ht
    constructor
    · exact scaled_gram_det_ne_zero_of_radius
        A (D a) E q t hdet hq (hProduct a) ht
    · exact scaled_gramInverse_frobNorm_le_of_radius
        A (D a) E q t hm hdet hq hE (hD a) ht

/-- Rowwise family adapter: a fixed row envelope and fixed operator envelope
    imply the same determinant and inverse certificates for every family
    member. -/
theorem fixed_radius_certificates_of_family_row_envelope
    {iota : Type*} {m n : Nat}
    (A : Fin m -> Fin n -> Real)
    (D : iota -> Fin m -> Fin n -> Real)
    (r : Fin m -> Real) (q : Real)
    (hm : 0 < m)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hq : 0 <= q)
    (hr : forall i, 0 <= r i)
    (hrow : forall a i, rectRowNorm2 (D a) i <= r i)
    (hProduct : forall a,
      rectOpNorm2Le
        (rectMatMul (undetAplusOfGramNonsingInv A) (D a)) q) :
    0 < PerturbationRadius A
          (PerturbationEntryEnvelopeOfRow r) q /\
      0 <= PerturbationGramInverseBound A /\
      forall a t,
        abs t <= PerturbationRadius A
          (PerturbationEntryEnvelopeOfRow r) q ->
        Not
            (Matrix.det
              (rectGram (seminormalConditionTransferScaledMatrix A (D a) t) :
                Matrix (Fin m) (Fin m) Real) = 0) /\
          frobNorm
              (undetGramNonsingInv
                (seminormalConditionTransferScaledMatrix A (D a) t)) <=
            PerturbationGramInverseBound A := by
  exact
    fixed_radius_certificates_of_family_entrywise_envelope
      A (PerturbationEntryEnvelopeOfRow r) D q hm hdet hq
      (PerturbationEntryEnvelopeOfRow_nonneg r hr)
      (fun a => abs_entry_le_entryEnvelopeOfRow
        (D a) r (hrow a))
      hProduct











/-- The finite relative bound with its perturbed determinant and
    Gram-inverse hypotheses derived from the normalized direction itself. -/
theorem finite_error_relative_bound_of_direction_envelope
    {m n : Nat}
    (nu : CVec n -> Real) (hnu : IsComplexVectorNorm nu)
    (habs : IsAbsoluteComplexVectorNorm nu)
    (A D E : Fin m -> Fin n -> Real)
    (b Deltab f : Fin m -> Real) (t : Real)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hb : Not (b = 0))
    (hE : forall i j, 0 <= E i j) (hf : forall i, 0 <= f i)
    (hD : forall i j, abs (D i j) <= E i j)
    (hDeltab : forall i, abs (Deltab i) <= f i)
    (ht : abs t <= PerturbationDirectionRadius A D E) :
    nu (realVecToComplex
        (fun j =>
          perturbedSolution A D b Deltab
                (undetGramNonsingInv
                  (seminormalConditionTransferScaledMatrix A D t)) t j -
            baseSolution A b
              (undetGramNonsingInv A) j)) /
        nu (realVecToComplex
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b)) <=
      (abs t *
            (nu (realVecToComplex
                (nullspaceMajorant A E b)) +
              nu (realVecToComplex
                (dataMajorant A E b f))) +
          abs t ^ 2 *
            (fixedRadiusCoefficient A D b Deltab
                  (undetGramNonsingInv A)
                  (PerturbationDirectionRadius A D E)
                  (PerturbationGramInverseBound A) *
              nu (realVecToComplex (fun _ : Fin n => (1 : Real))))) /
        nu (realVecToComplex
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b)) := by
  have hm : 0 < m := row_dimension_pos_of_rhs_ne_zero b hb
  have hcert :=
    fixed_radius_certificates_of_direction_envelope
      A D E hm hdet hE hD
  have htcert := hcert.2.2 t ht
  exact
    finite_error_relative_bound_of_gram_det_ne_zero
      nu hnu habs A D E b Deltab f
      (PerturbationDirectionRadius A D E)
      (PerturbationGramInverseBound A) t
      hdet htcert.1 hb hE hf hD hDeltab
      hcert.1.le hcert.2.1 ht htcert.2

/-- The normalized absolute-norm remainder in is `O(t^2)` on
    the derived neighborhood, with no local inverse hypothesis left to the
    caller. -/
theorem relative_remainder_isBigO_of_direction_envelope
    {m n : Nat}
    (nu : CVec n -> Real) (hnu : IsComplexVectorNorm nu)
    (habs : IsAbsoluteComplexVectorNorm nu)
    (A D E : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hb : Not (b = 0))
    (hE : forall i j, 0 <= E i j)
    (hD : forall i j, abs (D i j) <= E i j) :
    (fun t =>
      nu (realVecToComplex
          (exactRemainder A D b Deltab
            (undetGramNonsingInv A)
            (undetGramNonsingInv
              (seminormalConditionTransferScaledMatrix A D t)) t)) /
        nu (realVecToComplex
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b))) =O[nhds 0]
      (fun t : Real => t ^ 2) := by
  have hm : 0 < m := row_dimension_pos_of_rhs_ne_zero b hb
  have hcert :=
    fixed_radius_certificates_of_direction_envelope
      A D E hm hdet hE hD
  have hRemainderO :
      (fun t =>
        nu (realVecToComplex
          (exactRemainder A D b Deltab
            (undetGramNonsingInv A)
            (undetGramNonsingInv
              (seminormalConditionTransferScaledMatrix A D t)) t))) =O[nhds 0]
        (fun t : Real => t ^ 2) :=
    exactRemainder_absoluteNorm_isBigO
      nu hnu habs A D b Deltab (undetGramNonsingInv A)
      (fun t =>
        undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D t))
      (PerturbationDirectionRadius A D E)
      (PerturbationGramInverseBound A)
      hcert.1 hcert.2.1 (fun t ht => (hcert.2.2 t ht).2)
  have hNormalized :=
    hRemainderO.const_mul_left
      (Inv.inv
        (nu (realVecToComplex
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b))))
  simpa only [div_eq_mul_inv, mul_comm] using hNormalized

/-- the, in an arbitrary absolute norm.
    The displayed relative remainder is `O(t^2)`, and every determinant and
    inverse estimate used to justify that statement is derived from full row
    rank and the normalized direction envelope. -/
theorem relative_asymptotic_bound_of_direction_envelope
    {m n : Nat}
    (nu : CVec n -> Real) (hnu : IsComplexVectorNorm nu)
    (habs : IsAbsoluteComplexVectorNorm nu)
    (A D E : Fin m -> Fin n -> Real)
    (b Deltab f : Fin m -> Real)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hb : Not (b = 0))
    (hE : forall i j, 0 <= E i j) (hf : forall i, 0 <= f i)
    (hD : forall i j, abs (D i j) <= E i j)
    (hDeltab : forall i, abs (Deltab i) <= f i) :
    let x := rectMatMulVec (undetAplusOfGramNonsingInv A) b
    let remainderRatio : Real -> Real := fun t =>
      nu (realVecToComplex
          (exactRemainder A D b Deltab
            (undetGramNonsingInv A)
            (undetGramNonsingInv
              (seminormalConditionTransferScaledMatrix A D t)) t)) /
        nu (realVecToComplex x)
    And
      (remainderRatio =O[nhds 0] (fun t : Real => t ^ 2))
      (forall t,
        abs t <= PerturbationDirectionRadius A D E ->
        nu (realVecToComplex
            (fun j =>
              perturbedSolution A D b Deltab
                    (undetGramNonsingInv
                      (seminormalConditionTransferScaledMatrix A D t)) t j -
                baseSolution A b
                  (undetGramNonsingInv A) j)) /
            nu (realVecToComplex x) <=
          abs t *
              ((nu (realVecToComplex
                    (nullspaceMajorant A E b)) +
                  nu (realVecToComplex
                    (dataMajorant A E b f))) /
                nu (realVecToComplex x)) +
            remainderRatio t) := by
  have hm : 0 < m := row_dimension_pos_of_rhs_ne_zero b hb
  have hcert :=
    fixed_radius_certificates_of_direction_envelope
      A D E hm hdet hE hD
  exact
    relative_asymptotic_bound_of_gram_det_ne_zero
      nu hnu habs A D E b Deltab f
      (PerturbationDirectionRadius A D E)
      (PerturbationGramInverseBound A)
      hdet (fun t ht => (hcert.2.2 t ht).1) hb hE hf hD hDeltab
      hcert.1 hcert.2.1 (fun t ht => (hcert.2.2 t ht).2)

/-- Euclidean specialization of the exact equation expansion with an
    arbitrary proved first-order coefficient.  The result packages the actual
    normalized remainder as an `O(t^2)` function, rather than merely replacing
    it by a pointwise quadratic majorant. are
    obtained by supplying their respective first-order estimates. -/
theorem euclidean_relative_asymptotic_bound_of_firstOrder_bound
    {m n : Nat}
    (A D E : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (K : Real)
    (hm : 0 < m)
    (hdet :
      Not (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hE : forall i j, 0 <= E i j)
    (hD : forall i j, abs (D i j) <= E i j)
    (hxpos :
      0 < vecNorm2
        (rectMatMulVec (undetAplusOfGramNonsingInv A) b))
    (hfirst :
      vecNorm2
          (seminormalConditionTransferFirstOrder A D b Deltab
            (undetGramNonsingInv A)) <=
        K * vecNorm2
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b)) :
    let x := rectMatMulVec (undetAplusOfGramNonsingInv A) b
    let remainderRatio : Real -> Real := fun t =>
      vecNorm2
          (exactRemainder A D b Deltab
            (undetGramNonsingInv A)
            (undetGramNonsingInv
              (seminormalConditionTransferScaledMatrix A D t)) t) /
        vecNorm2 x
    And
      (remainderRatio =O[nhds 0] (fun t : Real => t ^ 2))
      (forall t,
        abs t <= PerturbationDirectionRadius A D E ->
        vecNorm2
            (fun j =>
              perturbedSolution A D b Deltab
                    (undetGramNonsingInv
                      (seminormalConditionTransferScaledMatrix A D t)) t j -
                baseSolution A b
                  (undetGramNonsingInv A) j) /
            vecNorm2 x <=
          abs t * K + remainderRatio t) := by
  dsimp only
  let x : Fin n -> Real :=
    rectMatMulVec (undetAplusOfGramNonsingInv A) b
  let firstOrder : Fin n -> Real :=
    seminormalConditionTransferFirstOrder A D b Deltab
      (undetGramNonsingInv A)
  let remainder : Real -> Fin n -> Real := fun t =>
    exactRemainder A D b Deltab
      (undetGramNonsingInv A)
      (undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D t)) t
  have hcert :=
    fixed_radius_certificates_of_direction_envelope
      A D E hm hdet hE hD
  constructor
  · have hO :
        (fun t => vecNorm2 (remainder t)) =O[nhds 0]
          (fun t : Real => t ^ 2) := by
      simpa [remainder] using
        (exactRemainder_vecNorm2_isBigO
          A D b Deltab (undetGramNonsingInv A)
          (fun t =>
            undetGramNonsingInv (seminormalConditionTransferScaledMatrix A D t))
          (PerturbationDirectionRadius A D E)
          (PerturbationGramInverseBound A)
          hcert.1 hcert.2.1 (fun t ht => (hcert.2.2 t ht).2))
    have hNormalized := hO.const_mul_left (vecNorm2 x)⁻¹
    simpa [x, remainder, div_eq_mul_inv, mul_comm] using hNormalized
  · intro t ht
    have hdet_t := (hcert.2.2 t ht).1
    have hscaled :
        vecNorm2 (fun j => t * firstOrder j) / vecNorm2 x <=
          abs t * K := by
      have hfirst' : vecNorm2 firstOrder <= K * vecNorm2 x := by
        simpa [firstOrder, x] using hfirst
      have hmul :
          abs t * vecNorm2 firstOrder <=
            abs t * (K * vecNorm2 x) :=
        mul_le_mul_of_nonneg_left hfirst' (abs_nonneg t)
      rw [vecNorm2_smul]
      calc
        abs t * vecNorm2 firstOrder / vecNorm2 x <=
            (abs t * (K * vecNorm2 x)) / vecNorm2 x :=
          div_le_div_of_nonneg_right hmul hxpos.le
        _ = abs t * K := by
           simp only [div_eq_mul_inv]
           have hxne : vecNorm2 x ≠ 0 := by
             simpa [x] using (ne_of_gt hxpos)
           calc
             abs t * (K * vecNorm2 x) * (vecNorm2 x)⁻¹ =
                 (abs t * K) * (vecNorm2 x * (vecNorm2 x)⁻¹) := by ring
             _ = abs t * K := by rw [mul_inv_cancel₀ hxne, mul_one]
    have hExpansion :=
      exact_expansion_of_gram_det_ne_zero
        A D b Deltab t hdet hdet_t
    rw [hExpansion]
    change
      vecNorm2 (fun j => t * firstOrder j + remainder t j) /
          vecNorm2 x <=
        abs t * K + vecNorm2 (remainder t) / vecNorm2 x
    calc
      vecNorm2 (fun j => t * firstOrder j + remainder t j) /
            vecNorm2 x <=
          (vecNorm2 (fun j => t * firstOrder j) +
              vecNorm2 (remainder t)) / vecNorm2 x :=
        div_le_div_of_nonneg_right
          (vecNorm2_add_le (fun j => t * firstOrder j) (remainder t))
          hxpos.le
      _ = vecNorm2 (fun j => t * firstOrder j) / vecNorm2 x +
          vecNorm2 (remainder t) / vecNorm2 x := by ring
      _ <= abs t * K + vecNorm2 (remainder t) / vecNorm2 x :=
        add_le_add hscaled le_rfl

end NumStability
