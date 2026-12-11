import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaBasic
import ComputationalMathematics.HDP.Matrix.OperatorNormIntegrability
import ComputationalMathematics.HDP.Matrix.OperatorNorm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# Regularity of the largest real symmetric eigenvalue

Rayleigh bounds give continuity and almost-everywhere measurability under
almost-everywhere symmetry. Finite sums inherit an actual operator-norm bound,
including empty families and arbitrary real bounds on the summands.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.RealSpectral
open NumStability.HDP.Matrix.RealSpectral
open NumStability.HDP.Matrix

private def coordinateQuadratic {n : ℕ} (A : RealMatrix n) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * A i j * v j

private lemma coordinateQuadratic_eq_native {n : ℕ} (A : RealMatrix n) (v : Fin n → ℝ) :
    coordinateQuadratic A v = NumStability.realMatrixQuadraticForm A (WithLp.toLp 2 v) := by
  change (∑ i, ∑ j, v i * A i j * v j) = ∑ i, v i * (∑ j, A i j * v j)
  simp only [Finset.mul_sum, mul_assoc]

private lemma coordinateQuadratic_scalar {n : ℕ} (t : ℝ) (v : Fin n → ℝ) :
    coordinateQuadratic (t • (1 : RealMatrix n)) v = t * ∑ i, v i ^ 2 := by
  simp [coordinateQuadratic, Matrix.one_apply, Finset.mul_sum, mul_comm, mul_left_comm, pow_two]

private lemma coordinateQuadratic_sub {n : ℕ} (A B : RealMatrix n) (v : Fin n → ℝ) :
    coordinateQuadratic (A-B) v = coordinateQuadratic A v - coordinateQuadratic B v := by
  simp [coordinateQuadratic, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma coordinateSumSquares_eq_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    (∑ i, v i ^ 2) = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The largest eigenvalue bounds every Rayleigh quadratic form. -/
theorem rayleigh_le_largest_eigenvalue {n : ℕ} (hn : 0 < n)
    (A : RealMatrix n) (hA : RawSymmetric A) (x : EuclideanSpace ℝ (Fin n)) :
    NumStability.realMatrixQuadraticForm A x ≤ largestEigenvalue A * ‖x‖ ^ 2 := by
  obtain ⟨lam, U, h⟩ := exists_raw_data A hA
  have hbound := (raw_list_max_properties hn h).2
  have ho := rawSpectralSum_le_of_pointwise id (fun _ => largestEigenvalue A) lam U hbound
  rw [raw_spectral_sum_identity h, raw_spectral_sum_constant h] at ho
  have hq := ho.2 (fun i => x i)
  change 0 ≤ coordinateQuadratic ((largestEigenvalue A) • (1 : RealMatrix n) - A) (fun i => x i) at hq
  rw [coordinateQuadratic_sub, coordinateQuadratic_scalar, coordinateQuadratic_eq_native,
    coordinateSumSquares_eq_norm_sq] at hq
  have hxx : WithLp.toLp 2 (fun i => x i) = x := rfl
  rw [hxx] at hq
  exact sub_nonneg.mp hq

/-- A unit eigenvector attains the largest Rayleigh value in positive dimension. -/
theorem exists_unit_rayleigh_largest {n : ℕ} (hn : 0 < n)
    (A : RealMatrix n) (hA : RawSymmetric A) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧
      NumStability.realMatrixQuadraticForm A x = largestEigenvalue A := by
  obtain ⟨lam, U, h⟩ := exists_raw_data A hA
  obtain ⟨i, hi⟩ := (raw_list_max_properties hn h).1
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun r => U r i)
  have hsq : (∑ r : Fin n, U r i ^ 2) = 1 := by
    simpa only [pow_two, ite_eq_left rfl] using! h.2.1 i i
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ r : Fin n, ‖U r i‖ ^ 2) = 1
    simp only [Real.norm_eq_abs, sq_abs, hsq, Real.sqrt_one]
  refine ⟨x, hx, ?_⟩
  have heig : Matrix.toEuclideanLin A x = lam i • x := by
    ext r
    exact h.2.2.2.2 r i
  unfold NumStability.realMatrixQuadraticForm
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one, hi]

private theorem abs_quadratic_le_opNorm {n : ℕ} (A : RealMatrix n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |NumStability.realMatrixQuadraticForm A x| ≤ NumStability.realMatrixOperatorNorm A * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖Matrix.toEuclideanLin A x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (NumStability.realMatrixOperatorNorm A * ‖x‖) * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      exact ContinuousLinearMap.le_opNorm (NumStability.realMatrixContinuousLinearMap A) x
    _ = _ := by ring

private theorem quadratic_sub {n : ℕ} (A B : RealMatrix n)
    (x : EuclideanSpace ℝ (Fin n)) :
    NumStability.realMatrixQuadraticForm (A-B) x =
      NumStability.realMatrixQuadraticForm A x - NumStability.realMatrixQuadraticForm B x := by
  have heq : Matrix.toEuclideanLin (A-B) x = Matrix.toEuclideanLin A x - Matrix.toEuclideanLin B x := by
    ext r
    change (∑ s, (A r s-B r s)*x s) = (∑ s, A r s*x s) - ∑ s, B r s*x s
    simp only [sub_mul, Finset.sum_sub_distrib]
  simp only [NumStability.realMatrixQuadraticForm, heq, inner_sub_left]

/-- A one-sided Weyl bound for two real symmetric matrices. -/
theorem largest_eigenvalue_sub_le_opNorm {n : ℕ} (hn : 0 < n)
    (A B : RealMatrix n) (hA : RawSymmetric A) (hB : RawSymmetric B) :
    largestEigenvalue A - largestEigenvalue B ≤ NumStability.realMatrixOperatorNorm (A-B) := by
  obtain ⟨x, hx, hqx⟩ := exists_unit_rayleigh_largest hn A hA
  have hb := rayleigh_le_largest_eigenvalue hn B hB x
  have hd := abs_quadratic_le_opNorm (A-B) x
  rw [hx, one_pow, mul_one] at hb hd
  rw [quadratic_sub, hqx] at hd
  have hle := (le_abs_self _).trans hd
  linarith

/-- The largest eigenvalue varies by at most the Euclidean operator norm. -/
theorem largest_eigenvalue_abs_sub_le_opNorm {n : ℕ} (hn : 0 < n)
    (A B : RealMatrix n) (hA : RawSymmetric A) (hB : RawSymmetric B) :
    |largestEigenvalue A - largestEigenvalue B| ≤ NumStability.realMatrixOperatorNorm (A-B) := by
  have hab := largest_eigenvalue_sub_le_opNorm hn A B hA hB
  have hba := largest_eigenvalue_sub_le_opNorm hn B A hB hA
  have hnorm : NumStability.realMatrixOperatorNorm (B-A) = NumStability.realMatrixOperatorNorm (A-B) := by
    change ‖realMatrixContinuousLinearMapLinear n n (B-A)‖ = ‖realMatrixContinuousLinearMapLinear n n (A-B)‖
    rw [show B-A = -(A-B) by abel, map_neg, norm_neg]
  rw [hnorm] at hba
  exact abs_le.mpr ⟨by linarith, hab⟩

/-- The linear symmetric part of a real square matrix. -/
def symmetricPartLinear (n : ℕ) : RealMatrix n →ₗ[ℝ] RealMatrix n where
  toFun A r s := (A r s + A s r) / 2
  map_add' A B := by
    ext r s
    change ((A r s+B r s)+(A s r+B s r))/2 = (A r s+A s r)/2 + (B r s+B s r)/2
    ring
  map_smul' c A := by
    ext r s
    change ((c*A r s)+(c*A s r))/2 = c*((A r s+A s r)/2)
    ring

/-- The symmetric-part map with its finite-dimensional continuity. -/
def symmetricPartContinuous (n : ℕ) : RealMatrix n →L[ℝ] RealMatrix n :=
  (symmetricPartLinear n).toContinuousLinearMap

/-- The symmetric part is real symmetric. -/
theorem symmetricPart_rawSymmetric {n : ℕ} (A : RealMatrix n) :
    RawSymmetric (symmetricPartContinuous n A) := by
  intro r s
  change (A r s+A s r)/2 = (A s r+A r s)/2
  ring

/-- The symmetric-part map fixes symmetric matrices. -/
theorem symmetricPart_eq_of_rawSymmetric {n : ℕ} (A : RealMatrix n) (hA : RawSymmetric A) :
    symmetricPartContinuous n A = A := by
  ext r s
  change (A r s+A s r)/2 = A r s
  rw [hA s r]
  ring

/-- The largest eigenvalue of the symmetric part is globally Lipschitz. -/
theorem lipschitz_largest_eigenvalue_symmetricPart {n : ℕ} (hn : 0 < n) :
    LipschitzWith ‖(realMatrixContinuousLinearMapContinuous n n).comp (symmetricPartContinuous n)‖₊
      (fun A : RealMatrix n => largestEigenvalue (symmetricPartContinuous n A)) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  have h := largest_eigenvalue_abs_sub_le_opNorm hn
    (symmetricPartContinuous n A) (symmetricPartContinuous n B)
    (symmetricPart_rawSymmetric A) (symmetricPart_rawSymmetric B)
  rw [Real.dist_eq]
  refine h.trans ?_
  have hm := ContinuousLinearMap.le_opNorm
    ((realMatrixContinuousLinearMapContinuous n n).comp (symmetricPartContinuous n)) (A-B)
  rw [← map_sub (symmetricPartContinuous n) A B]
  change ‖((realMatrixContinuousLinearMapContinuous n n).comp (symmetricPartContinuous n)) (A-B)‖ ≤ _
  simpa only [coe_nnNorm, dist_eq_norm] using hm


/-- The largest eigenvalue of the symmetric part is continuous. -/
theorem continuous_largest_eigenvalue_symmetricPart {n : ℕ} (hn : 0 < n) :
    Continuous (fun A : RealMatrix n => largestEigenvalue (symmetricPartContinuous n A)) :=
  (lipschitz_largest_eigenvalue_symmetricPart hn).continuous

/-- Coordinate measurability and almost-everywhere symmetry imply eigenvalue measurability. -/
theorem aemeasurable_largest_eigenvalue_of_ae_symmetric
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) (A : Ω → RealMatrix n)
    (hA : ∀ r s, Measurable (fun ω => A ω r s))
    (hSym : ∀ᵐ ω ∂μ, RawSymmetric (A ω)) :
    AEMeasurable (fun ω => largestEigenvalue (A ω)) μ := by
  have hM : @Measurable Ω (Fin n → Fin n → ℝ) inferInstance inferInstance A :=
    Measurable.of_eval (fun r => Measurable.of_eval (fun s => hA r s))
  have hΦc : Continuous (fun B : Fin n → Fin n → ℝ =>
      largestEigenvalue (symmetricPartContinuous n B)) :=
    continuous_largest_eigenvalue_symmetricPart hn
  have hΦ := hΦc.measurable.comp hM
  apply hΦ.aemeasurable.congr
  filter_upwards [hSym] with ω hω
  change largestEigenvalue (symmetricPartContinuous n (A ω)) = largestEigenvalue (A ω)
  rw [symmetricPart_eq_of_rawSymmetric (A ω) hω]

/-- The Euclidean operator norm bounds the largest symmetric eigenvalue. -/
theorem largest_eigenvalue_le_opNorm {n : ℕ} (hn : 0 < n)
    (A : RealMatrix n) (hA : RawSymmetric A) :
    largestEigenvalue A ≤ NumStability.realMatrixOperatorNorm A := by
  obtain ⟨lam, U, h⟩ := exists_raw_data A hA
  obtain ⟨i, hi⟩ := (raw_list_max_properties hn h).1
  calc
    largestEigenvalue A = lam i := hi.symm
    _ ≤ |lam i| := le_abs_self _
    _ ≤ _ := abs_eigenvalue_le_euclideanOperatorNorm h i

/-- A measurable, almost-everywhere symmetric, bounded matrix family has a measurable and bounded largest sum eigenvalue. -/
theorem finite_sum_largest_eigenvalue_inputs
    {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} (hn : 0 < n)
    (μ : Measure Ω) (X : Fin N → Ω → RealMatrix n)
    (hX : ∀ i r s, Measurable (fun ω => X i ω r s))
    (hSym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω)) (K : ℝ)
    (hNorm : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K) :
    AEMeasurable (fun ω => largestEigenvalue (∑ i, X i ω)) μ ∧
      ∀ᵐ ω ∂μ, largestEigenvalue (∑ i, X i ω) ≤ (N : ℝ) * max K 0 := by
  have hCoords (r s : Fin n) : Measurable (fun ω => (∑ i, X i ω) r s) := by
    simpa only [Matrix.sum_apply] using
      (Finset.measurable_sum Finset.univ (fun i _ => hX i r s))
  have hJointSym : ∀ᵐ ω ∂μ, ∀ i, RawSymmetric (X i ω) := ae_all_iff.mpr hSym
  have hSumSym : ∀ᵐ ω ∂μ, RawSymmetric (∑ i, X i ω) := by
    filter_upwards [hJointSym] with ω hω
    intro r s
    simpa only [Matrix.sum_apply] using
      (Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hω i r s))
  refine ⟨aemeasurable_largest_eigenvalue_of_ae_symmetric hn μ _ hCoords hSumSym, ?_⟩
  have hJointNorm : ∀ᵐ ω ∂μ, ∀ i, NumStability.realMatrixOperatorNorm (X i ω) ≤ K :=
    ae_all_iff.mpr hNorm
  filter_upwards [hSumSym, hJointNorm] with ω hsym hnorm
  calc
    largestEigenvalue (∑ i, X i ω) ≤ NumStability.realMatrixOperatorNorm (∑ i, X i ω) :=
      largest_eigenvalue_le_opNorm hn _ hsym
    _ ≤ ∑ i, NumStability.realMatrixOperatorNorm (X i ω) := realMatrixOperatorNorm_sum_le _
    _ ≤ ∑ _i : Fin N, max K 0 := Finset.sum_le_sum (fun i _ => (hnorm i).trans (le_max_left _ _))
    _ = (N : ℝ) * max K 0 := by simp [nsmul_eq_mul]

end NumStability.HDP.Matrix.RealSpectral
