import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein
import ComputationalMathematics.HDP.Matrix.MomentGeneratingFunction
import ComputationalMathematics.HDP.Matrix.RealSpectral.LogOrder

/-!
# The MGF of a bounded real symmetric random matrix

Complexification transports the one-sample MGF bound to real matrices with the
Euclidean operator norm. The bound includes both parameter signs and every
finite dimension on an arbitrary probability space. Boundedness supplies the
second-moment and exponential integrability conclusions.

Explicit matrix types retain the matrix-ring exponential at each occurrence.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.RealSpectral.MomentGeneratingFunction
open NumStability

/-- Complex C⋆-matrices as a normed algebra over `ℚ`, by restriction of scalars from `ℂ`. -/
local instance cstarRatNormedAlgebra {n : ℕ} :
    NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- Complexification commutes with the actual matrix exponential. -/
private lemma complex_exp {n : ℕ} (A : RealMatrix n) :
    finiteComplexCStarMatrix (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp A) =
      NormedSpace.exp (finiteComplexCStarMatrix A) := by
  simpa only [finiteMatrixExp] using finiteComplexCStarMatrix_finiteMatrixExp A

/-- Complexification preserves real scalar multiplication. -/
private lemma complex_smul {n : ℕ} (r : ℝ) (A : RealMatrix n) :
    finiteComplexCStarMatrix (r • A) = r • finiteComplexCStarMatrix A := by
  change (LogOrder.complexHom n) (r • A) = r • (LogOrder.complexHom n) A
  simp only [map_smul]

private lemma complex_sub {n : ℕ} (A B : RealMatrix n) :
    finiteComplexCStarMatrix (A - B) = finiteComplexCStarMatrix A - finiteComplexCStarMatrix B := by
  change (LogOrder.complexHom n) (A - B) = (LogOrder.complexHom n) A - (LogOrder.complexHom n) B
  exact map_sub _ A B

/-- Real square matrices as a real normed space under the entrywise supremum norm. -/
local instance realMatrixNormedSpace {n : ℕ} : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace

/-- The Borel measurable structure on real square matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (RealMatrix n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel measurable structure on complex C⋆-matrices. -/
local instance cstarMeasurableSpace {n : ℕ} :
    MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance cstarBorelSpace {n : ℕ} :
    BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance cstarFiniteDimComplex {n : ℕ} :
    FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
local instance cstarFiniteDimReal {n : ℕ} :
    FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _

open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

/-- Actual real matrix MGF transport for all finite dimensions and arbitrary probability laws. -/
theorem integral_exp_le_exp_secondMoment {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → RealMatrix n} (hm : Measurable X)
    (hsym : ∀ᵐ ω ∂μ, RawSymmetric (X ω))
    (hmean : (∫ ω, X ω ∂μ) = 0) {theta K : ℝ}
    (hwin : |theta| * K < 3)
    (hb : ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X ω) ≤ K) :
    Integrable (fun ω => X ω * X ω) μ ∧
    Integrable (fun ω => (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (theta • X ω))) μ ∧
    RawPSD ((show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (((theta^2/2)/(1-|theta| * K/3)) •
      (∫ ω, X ω * X ω ∂μ))) -
      (∫ ω, (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (theta • X ω)) ∂μ)) := by
  have hmC : Measurable (fun ω => finiteComplexCStarMatrix (X ω)) :=
    realMatrixComplexificationCLM.continuous.measurable.comp hm
  have hbC : ∀ᵐ ω ∂μ, ‖finiteComplexCStarMatrix (X ω)‖ ≤ K := by
    simpa only [norm_complexification_eq_real_operatorNorm] using hb
  have hK : 0 ≤ K := by
    obtain ⟨ω,hω⟩ := hbC.exists
    exact (norm_nonneg _).trans hω
  have hi := bounded_real_integrable μ hm hK hb
  have hsa : ∀ᵐ ω ∂μ, IsSelfAdjoint (finiteComplexCStarMatrix (X ω)) := by
    filter_upwards [hsym] with ω hω
    exact finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ hω
  have hmeanC : (∫ ω, finiteComplexCStarMatrix (X ω) ∂μ) = 0 := by
    rw [integral_complexification hi.1, hmean, complexification_matrix_zero]
  have heiC := NumStability.HDP.Matrix.MomentGeneratingFunction.integrable_exp_smul μ
    hmC.aestronglyMeasurable hsa hK hbC theta
  have hei : Integrable (fun ω => (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (theta • X ω))) μ := by
    have hp := realPartCLM.integrable_comp heiC
    simpa only [← complex_smul, ← complex_exp, realPart_complexification] using hp
  have hv : finiteComplexCStarMatrix (∫ ω, X ω * X ω ∂μ) =
      ∫ ω, finiteComplexCStarMatrix (X ω) * finiteComplexCStarMatrix (X ω) ∂μ := by
    rw [← integral_complexification hi.2]
    simp only [complexification_square]
  have he : finiteComplexCStarMatrix
      (∫ ω, (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (theta • X ω)) ∂μ) =
      ∫ ω, NormedSpace.exp (theta • finiteComplexCStarMatrix (X ω)) ∂μ := by
    rw [← integral_complexification hei]
    simp only [complex_exp, complex_smul]
  have hbound := NumStability.HDP.Matrix.MomentGeneratingFunction.integral_exp_le_exp_variance μ
    hmC.aestronglyMeasurable hsa hmeanC hwin hbC
  refine ⟨hi.2,hei,?_⟩
  apply LogOrder.rawPSD_of_complex_nonneg
  rw [complex_sub, complex_exp, complex_smul, hv, he]
  exact sub_nonneg.mpr hbound

/-- The parameter window for positive K, with genuine matrix squares. -/
theorem integral_exp_le_exp_secondMoment_of_window {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → RealMatrix n} (hm : Measurable X)
    (hsym : ∀ᵐ ω ∂μ, RawSymmetric (X ω))
    (hmean : (∫ ω, X ω ∂μ) = 0) {K : ℝ} (hK : 0 < K)
    (hb : ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X ω) ≤ K)
    (theta : ℝ) (hwindow : |theta| < 3 / K) :
    Integrable (fun ω => (X ω)^2) μ ∧
    Integrable (fun ω => (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (theta • X ω))) μ ∧
    RawPSD ((show Matrix (Fin n) (Fin n) ℝ from
      NormedSpace.exp (((theta^2/2)/(1-|theta| * K/3)) • (∫ ω, (X ω)^2 ∂μ))) -
      (∫ ω, (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (theta • X ω)) ∂μ)) := by
  simpa only [pow_two] using
    integral_exp_le_exp_secondMoment μ hm hsym hmean ((lt_div_iff₀ hK).mp hwindow) hb

end NumStability.HDP.Matrix.RealSpectral.MomentGeneratingFunction
