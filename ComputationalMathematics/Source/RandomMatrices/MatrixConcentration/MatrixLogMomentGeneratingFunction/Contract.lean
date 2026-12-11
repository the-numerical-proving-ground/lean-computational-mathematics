import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMomentGeneratingFunction.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMGFCoordinateNorm.Contract
import ComputationalMathematics.Analysis.Probability.Expectation.Bochner
import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinBounds

/-!
# Proof of the matrix log-MGF bound

Independence through Borel events of matrices is `iIndepFun` (`independentMatrixEvents_iff`),
the power series is the matrix exponential (`matrixExp_eq`), and for integrable functions the
entrywise and scalar Lebesgue expectations equal the Bochner integrals. Hence the statement is
equivalent to the formulation with Bochner integrals and the coordinate operator norm, which is
already proved.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NumStability.HDP.Contract.MatrixLogMomentGeneratingFunction

open NumStability.HDP.Matrix.RealSpectral NumStability.LebesgueExpectation

/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNormedSpace (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMeasurable (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _

theorem independentMatrixEvents_iff {Ω : Type u} [MeasurableSpace Ω] {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → RealMatrix n) :
    IndependentMatrixEvents μ X ↔ iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  exact ⟨fun h I A hA => h I A hA, fun h I A hA => h I hA⟩

theorem matrixExp_eq {n : ℕ} (A : RealMatrix n) :
    matrixExp A = MatrixLogMGFCoordinateNorm.matrixExp A :=
  (congrFun (NormedSpace.exp_eq_tsum ℝ) A).symm

theorem statement_equivalence :
    matrixLogMGFStatement.{u} ↔ MatrixLogMGFCoordinateNorm.matrixLogMGFStatement.{u} := by
  constructor
  · intro h n N hn hN
    dsimp only
    intro Ω _ μ _ X K hm hsym hmean hb hind θ hθ
    have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K := by
      simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
    have hmean' : ∀ i, coordinateExpectation μ (X i) = 0 := by
      intro i
      rw [coordinateExpectation_eq_integral ((actual_moments μ X hm hb' i).1)]
      exact hmean i
    have hr := h n N hn hN Ω μ X K hm hsym hmean' hb
      ((independentMatrixEvents_iff μ X).mpr hind) θ hθ
    dsimp only at hr
    simp only [matrixExp_eq] at hr
    have hM : ∀ i, coordinateExpectation μ
        (fun ω => MatrixLogMGFCoordinateNorm.matrixExp (θ • X i ω)) =
        ∫ ω, MatrixLogMGFCoordinateNorm.matrixExp (θ • X i ω) ∂μ :=
      fun i => coordinateExpectation_eq_integral (hr.1 i)
    have hY := expectation_eq_integral hr.2.2.1
    simpa only [hM, hY] using hr
  · intro h n N hn hN
    dsimp only
    intro Ω _ μ _ X K hm hsym hmean hb hind θ hθ
    have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K := by
      simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
    have hmean' : ∀ i, (∫ ω, X i ω ∂μ) = 0 := by
      intro i
      rw [← coordinateExpectation_eq_integral ((actual_moments μ X hm hb' i).1)]
      exact hmean i
    have hr := h n N hn hN Ω μ X K hm hsym hmean' hb
      ((independentMatrixEvents_iff μ X).mp hind) θ hθ
    dsimp only at hr
    have hM : ∀ i, coordinateExpectation μ
        (fun ω => MatrixLogMGFCoordinateNorm.matrixExp (θ • X i ω)) =
        ∫ ω, MatrixLogMGFCoordinateNorm.matrixExp (θ • X i ω) ∂μ :=
      fun i => coordinateExpectation_eq_integral (hr.1 i)
    have hY := expectation_eq_integral hr.2.2.1
    simpa only [hM, hY, matrixExp_eq] using hr

theorem contract : matrixLogMGFStatement.{u} :=
  statement_equivalence.mpr MatrixLogMGFCoordinateNorm.contract

end NumStability.HDP.Contract.MatrixLogMomentGeneratingFunction
