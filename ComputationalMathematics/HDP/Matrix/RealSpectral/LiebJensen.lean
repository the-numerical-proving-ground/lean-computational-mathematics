import ComputationalMathematics.Analysis.MatrixBernstein.LiebJensenIntegrable
import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein
import ComputationalMathematics.HDP.Matrix.RealSpectral.LiebTrace

/-!
# Lieb's inequality for real symmetric random matrices

Complexification transports arbitrary-law Lieb Jensen to actual real matrix
exponentials. A finite exponential first moment yields a positive definite
expectation, integrability of the shifted trace exponential and the exact
trace comparison. The exponent itself need not be integrable or bounded.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.RealSpectral.LiebJensen
open NumStability
/-- Complex `n × n` C⋆-matrices as a normed algebra over `ℚ`, by restriction of scalars. -/
local instance cstarRatNormedAlgebra {n : ℕ} :
    NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _
/-- Real `n × n` matrices form a real normed space for the elementwise norm. -/
local instance realMatrixNormedSpace {n : ℕ} : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (RealMatrix n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel σ-algebra on complex `n × n` C⋆-matrices. -/
local instance cstarMeasurableSpace {n : ℕ} :
    MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance cstarBorelSpace {n : ℕ} :
    BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩

private lemma complex_exp {n : ℕ} (A : RealMatrix n) :
    finiteComplexCStarMatrix (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp A) =
      NormedSpace.exp (finiteComplexCStarMatrix A) := by
  simpa only [finiteMatrixExp] using finiteComplexCStarMatrix_finiteMatrixExp A

private lemma real_posDef_of_complex_strict {n : ℕ} {A : RealMatrix n}
    (h : IsStrictlyPositive (finiteComplexCStarMatrix A)) : Matrix.PosDef A := by
  have hpsd := LogOrder.rawPSD_of_complex_nonneg h.nonneg
  have hc := cstarMatrix_isStrictlyPositive_to_matrix_posDef h
  apply Matrix.PosDef.of_dotProduct_mulVec_pos ((rawPSD_iff_posSemidef A).mp hpsd).isHermitian
  intro v hv
  have hvc : (fun i => (v i : ℂ)) ≠ 0 := by
    intro hzero
    apply hv
    funext i
    exact Complex.ofReal_eq_zero.mp (congrFun hzero i)
  have hq := (Complex.pos_iff.mp (hc.dotProduct_mulVec_pos hvc)).1
  simpa [finiteComplexCStarMatrix, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul, Complex.mul_re, mul_assoc] using hq

open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

/-- No integrability or uniform bound on the exponent itself is assumed. -/
theorem integral_trace_exp_add_le {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : RealMatrix n} (hH : RawSymmetric H) {Z : Ω → RealMatrix n}
    (hZ : ∀ᵐ ω ∂μ, RawSymmetric (Z ω))
    (hZi : Integrable (fun ω =>
      (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (Z ω))) μ) :
    RawPSD (∫ ω, (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (Z ω)) ∂μ) ∧
      IsUnit (∫ ω, (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (Z ω)) ∂μ) ∧
      Integrable (fun ω => Matrix.trace
        (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (H + Z ω))) μ ∧
      (∫ ω, Matrix.trace
        (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (H + Z ω)) ∂μ) ≤
        LiebTrace.traceFunctional H
          (∫ ω, (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (Z ω)) ∂μ) := by
  have hHC := finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric H hH
  have hZC : ∀ᵐ ω ∂μ, IsSelfAdjoint (finiteComplexCStarMatrix (Z ω)) :=
    hZ.mono fun ω hω => finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ hω
  have hZiC : Integrable (fun ω => NormedSpace.exp (finiteComplexCStarMatrix (Z ω))) μ := by
    simpa only [complex_exp] using integrable_complexification hZi
  have h := NumStability.MatrixBernsteinGeneralLaw.IntegrableLieb.integral_trace_exp_add_le_of_integrable_exp
    hHC hZC hZiC
  have hmean : (∫ ω, NormedSpace.exp (finiteComplexCStarMatrix (Z ω)) ∂μ) =
      finiteComplexCStarMatrix
        (∫ ω, (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (Z ω)) ∂μ) := by
    rw [← integral_complexification hZi]
    simp only [complex_exp]
  rw [hmean] at h
  have hp := real_posDef_of_complex_strict h.1
  have hpsd := (rawPSD_iff_posSemidef _).mpr hp.posSemidef
  have heq : (fun ω => (cstarMatrixTrace (NormedSpace.exp
      (finiteComplexCStarMatrix H + finiteComplexCStarMatrix (Z ω)))).re) =
      (fun ω => Matrix.trace
        (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (H + Z ω))) := by
    funext ω
    rw [← finiteComplexCStarMatrix_add,
      cstarMatrixTrace_normed_exp_finiteComplexCStarMatrix_re]
    rfl
  have hb := h.2.2
  rw [heq, ← liebTraceFunctional_eq_normedSpace_exp hHC,
    LiebTrace.complex_functional_eq hH hpsd.1] at hb
  exact ⟨hpsd, hp.isUnit, by simpa only [heq] using h.2.1, hb⟩

end NumStability.HDP.Matrix.RealSpectral.LiebJensen
