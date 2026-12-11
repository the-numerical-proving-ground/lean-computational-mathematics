import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.TraceMomentGeneratingFunctionReduction.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.Laplace
import ComputationalMathematics.HDP.Matrix.RealSpectral.GoldenThompson
import ComputationalMathematics.HDP.Matrix.RealSpectral.SpectralOrder
import ComputationalMathematics.HDP.Matrix.RealSpectral.TraceOrder

/-!
# Proof of the reduction of the largest-eigenvalue MGF to a trace

An orthonormal spectral decomposition of a symmetric matrix `A` is carried along by scalar
multiplication and by the spectral exponential, so `exp(θ A)` has eigenvalues `exp(θ λᵢ)` with
the same eigenvectors. Hence `λ_max(exp(θ A)) = exp(θ λ_max(A))`, and the trace
`tr exp(θ A) = ∑ᵢ exp(θ λᵢ)` lies between `λ_max(exp(θ A))` and `n exp(θ λ_max(A))`. The function
`A ↦ tr exp(θ A)` is continuous, so `c` is measurable, and `c ≤ n a` with `a` integrable gives
the integrability of `c`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.TraceMomentGeneratingFunctionReduction
open NumStability.HDP.Matrix.RealSpectral
/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩

private theorem data_smul {n : ℕ} {A : RealMatrix n} {lam : Fin n → ℝ}
    {U : RealMatrix n} (h : RawSpectralData A lam U) (θ : ℝ) :
    RawSpectralData (θ • A) (fun i => θ * lam i) U := by
  refine ⟨?_, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro r s
    change θ * A r s = θ * A s r
    rw [h.1 r s]
  · intro r s
    change θ * A r s = ∑ i, (θ * lam i) * U r i * U s i
    rw [h.2.2.2.1 r s, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro r i
    change (∑ s, (θ * A r s) * U s i) = (θ * lam i) * U r i
    calc
      _ = θ * ∑ s, A r s * U s i := by simp only [Finset.mul_sum, mul_assoc]
      _ = _ := by rw [h.2.2.2.2 r i]; ring

private theorem data_image {n : ℕ} {A : RealMatrix n} {lam : Fin n → ℝ}
    {U : RealMatrix n} (h : RawSpectralData A lam U) (f : ℝ → ℝ) :
    RawSpectralData (RawSpectralSum f lam U) (fun i => f (lam i)) U := by
  refine ⟨rawSpectralSum_symmetric f lam U, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro r s
    rfl
  · intro r i
    have hm : RawSpectralSum f lam U * U = U * Matrix.diagonal (fun j => f (lam j)) := by
      rw [raw_sum_eq_conjugate, Matrix.mul_assoc, raw_columns_star_mul_self h, Matrix.mul_one]
    change (RawSpectralSum f lam U * U) r i = f (lam i) * U r i
    rw [hm, Matrix.mul_diagonal, mul_comm]

private theorem exponential_facts {n : ℕ} (hn : 0 < n) {A : RealMatrix n}
    (hA : RawSymmetric A) {θ : ℝ} (hθ : 0 ≤ θ) :
    NumStability.HDP.Matrix.RealSpectral.largestEigenvalue (matrixExp (θ • A)) =
        Real.exp (θ * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue A) ∧
      0 ≤ Matrix.trace (matrixExp (θ • A)) ∧
      NumStability.HDP.Matrix.RealSpectral.largestEigenvalue (matrixExp (θ • A)) ≤
        Matrix.trace (matrixExp (θ • A)) ∧
      Matrix.trace (matrixExp (θ • A)) ≤
        (n : ℝ) * Real.exp (θ * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue A) := by
  classical
  obtain ⟨lam, U, hd⟩ := exists_raw_data A hA
  have hθd := data_smul hd θ
  have heq : RawSpectralSum Real.exp (fun i => θ * lam i) U = matrixExp (θ • A) :=
    rawSpectralImage_exp_eq_exp ⟨_, _, hθd, rfl⟩
  have hE : RawSpectralData (matrixExp (θ • A)) (fun i => Real.exp (θ * lam i)) U := by
    rw [← heq]
    exact data_image hθd Real.exp
  have hmaxA := raw_list_max_properties hn hd
  have hmaxE := raw_list_max_properties hn hE
  have htrace : Matrix.trace (matrixExp (θ • A)) = ∑ i, Real.exp (θ * lam i) := by
    rw [← heq]
    exact TraceOrder.trace_spectralSum hθd Real.exp
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · obtain ⟨i, hi⟩ := hmaxE.1
      rw [← hi]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmaxA.2 i) hθ)
    · obtain ⟨i, hi⟩ := hmaxA.1
      rw [← hi]
      exact hmaxE.2 i
  · rw [htrace]
    exact Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
  · obtain ⟨i, hi⟩ := hmaxE.1
    rw [← hi, htrace]
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin n => Real.exp (θ * lam j))
      (fun j _ => (Real.exp_pos (θ * lam j)).le) (Finset.mem_univ i)
  · rw [htrace]
    calc
      _ ≤ ∑ _i : Fin n, Real.exp (θ * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue A) :=
        Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hmaxA.2 i) hθ))
      _ = _ := by simp

theorem contract : traceMGFReductionStatement.{u} := by
  unfold traceMGFReductionStatement
  simp_rw [NumStability.realMatrixCoordinateOperatorNorm_eq]
  intro n N hn Ω _ μ _ X K hm hsym _ hb _ θ hθ
  let S : Ω → RealMatrix n := fun o => ∑ i, X i o
  let a : Ω → ℝ := fun o => Real.exp (θ * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue (S o))
  let b : Ω → ℝ := fun o => NumStability.HDP.Matrix.RealSpectral.largestEigenvalue (matrixExp (θ • S o))
  let c : Ω → ℝ := fun o => Matrix.trace (matrixExp (θ • S o))
  have hsum : Measurable S := Finset.measurable_sum Finset.univ (fun i _ => hm i)
  have hsymSum : ∀ᵐ o ∂μ, RawSymmetric (S o) := by
    filter_upwards [ae_all_iff.mpr hsym] with o ho
    intro r s
    simpa only [S, Matrix.sum_apply] using
      Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => ho i r s)
  have hFacts : ∀ᵐ o ∂μ,
      b o = a o ∧ 0 ≤ c o ∧ b o ≤ c o ∧ c o ≤ (n : ℝ) * a o := by
    filter_upwards [hsymSum] with o ho
    exact exponential_facts hn ho hθ
  have ia : Integrable a μ :=
    (finite_sum_largest_exponential_inputs hn μ X hm hsym hb hθ).2.2
  have hab : a =ᵐ[μ] b := hFacts.mono (fun _ h => h.1.symm)
  have ib : Integrable b μ := ia.congr hab
  have hcont : Continuous (fun A : RealMatrix n => Matrix.trace (matrixExp (θ • A))) := by
    have hComplex := NumStability.MatrixBernsteinGeneralLaw.SumMGF.continuous_trExp.comp
      (NumStability.MatrixBernsteinGeneralLaw.realMatrixComplexificationCLM.continuous.comp
        (show Continuous (fun A : RealMatrix n => θ • A) from continuous_const_smul θ))
    have heq : (fun A : RealMatrix n =>
        NumStability.MatrixBernsteinGeneralLaw.SumMGF.trExp
          (NumStability.MatrixBernsteinGeneralLaw.realMatrixComplexificationCLM (θ • A))) =
        (fun A : RealMatrix n => Matrix.trace (matrixExp (θ • A))) := by
      funext A
      change (NumStability.cstarMatrixTrace (NormedSpace.exp
        (NumStability.finiteComplexCStarMatrix (θ • A)))).re = _
      rw [NumStability.cstarMatrixTrace_normed_exp_finiteComplexCStarMatrix_re]
      rfl
    rw [← heq]
    exact hComplex
  have hcm : AEStronglyMeasurable c μ := (hcont.measurable.comp hsum).aestronglyMeasurable
  have ic : Integrable c μ := by
    apply (ia.const_mul (n : ℝ)).mono' hcm
    filter_upwards [hFacts] with o ho
    rw [Real.norm_eq_abs, abs_of_nonneg ho.2.1]
    exact ho.2.2.2
  change Integrable a μ ∧ Integrable b μ ∧ Integrable c μ ∧
    (∀ᵐ o ∂μ, a o = b o ∧ b o ≤ c o) ∧
    (∫ o, a o ∂μ) = (∫ o, b o ∂μ) ∧ (∫ o, b o ∂μ) ≤ (∫ o, c o ∂μ)
  exact ⟨ia, ib, ic, hFacts.mono (fun _ h => ⟨h.1.symm, h.2.2.1⟩),
    integral_congr_ae hab, integral_mono_ae ib ic (hFacts.mono (fun _ h => h.2.2.1))⟩

end NumStability.HDP.Contract.TraceMomentGeneratingFunctionReduction
