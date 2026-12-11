import ComputationalMathematics.Analysis.MatrixBernstein.LiebJensenIntegrable
import ComputationalMathematics.Analysis.MatrixBernstein.LawTransport
import ComputationalMathematics.HDP.Matrix.RealSpectral.LiebTrace

/-!
# Arbitrary positive matrix laws and the real Lieb trace functional

Transport the genuine Bochner expectation and the specific Lieb trace function
through real complexification. Integrability of the positive matrix law gives
a positive definite mean and integrability of the scalar function; no uniform
spectral margin, finite support or independence is needed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.RealSpectral.LiebJensenPositive
open NumStability
/-- The normed `ℚ`-algebra on complex `CStarMatrix` matrices, by restricting scalars from `ℂ`. -/
local instance cstarRatNormedAlgebra {n : ℕ} :
    NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _
/-- The real normed space structure on real square matrices for the entrywise sup norm. -/
local instance realMatrixNormedSpace {n : ℕ} : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real square matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (RealMatrix n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel σ-algebra on complex square `CStarMatrix` matrices. -/
local instance cstarMeasurableSpace {n : ℕ} :
    MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance cstarBorelSpace {n : ℕ} :
    BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩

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

/-- Jensen for arbitrary integrable positive real matrix laws. -/
theorem integral_traceFunctional_le {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : RealMatrix n} (hH : RawSymmetric H) {X : Ω → RealMatrix n}
    (hXi : Integrable X μ)
    (hX : ∀ᵐ ω ∂μ, RawPSD (X ω) ∧ IsUnit (X ω)) :
    RawPSD (∫ ω, X ω ∂μ) ∧ IsUnit (∫ ω, X ω ∂μ) ∧
      Integrable (fun ω => LiebTrace.traceFunctional H (X ω)) μ ∧
      (∫ ω, LiebTrace.traceFunctional H (X ω) ∂μ) ≤
        LiebTrace.traceFunctional H (∫ ω, X ω ∂μ) := by
  have hHC := finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric H hH
  have hXC : ∀ᵐ ω ∂μ, IsStrictlyPositive (finiteComplexCStarMatrix (X ω)) :=
    hX.mono fun _ h => LiebTrace.complex_strictPositive h.1 h.2
  have hXiC := integrable_complexification hXi
  have hmean := integral_complexification hXi
  have hpC := CStarMatrixExpectation.cstarMatrix_integral_isStrictlyPositive_of_ae hXiC hXC
  rw [hmean] at hpC
  have hp := real_posDef_of_complex_strict hpC
  have hpsd := (rawPSD_iff_posSemidef _).mpr hp.posSemidef
  have heq : (fun ω => liebTraceFunctional (finiteComplexCStarMatrix H)
      (finiteComplexCStarMatrix (X ω))) =ᵐ[μ]
      (fun ω => LiebTrace.traceFunctional H (X ω)) :=
    hX.mono fun _ h => LiebTrace.complex_functional_eq hH h.1.1
  have hi := IntegrableLieb.integrable_liebTraceFunctional_of_integrable hHC hXiC hXC
  have hb := IntegrableLieb.integral_liebTraceFunctional_le_of_integrable hHC hXiC hXC
  rw [hmean, LiebTrace.complex_functional_eq hH hpsd.1, integral_congr_ae heq] at hb
  exact ⟨hpsd, hp.isUnit, hi.congr heq, hb⟩

end NumStability.HDP.Matrix.RealSpectral.LiebJensenPositive
