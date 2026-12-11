import ComputationalMathematics.HDP.Matrix.RealSpectral.Laplace
import ComputationalMathematics.HDP.Matrix.RealSpectral.LiebJensen
import ComputationalMathematics.HDP.Matrix.RealSpectral.LogOrder

/-!
# Real matrix logarithm moment-generating-function bounds

Full independent laws of bounded almost-surely symmetric real matrices yield
integrable matrix exponentials, positive invertible exponential expectations,
actual spectral logarithms and a single-trace MGF bound. The original matrix
exponential, Euclidean operator norm and arbitrary measurable probability-space
realizations are retained. Centering is unnecessary for this MGF inequality;
all finite families, including empty families, are covered.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.RealSpectral.LogMGF
open NumStability
open NumStability.HDP.Matrix.RealSpectral
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.SumMGF
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization
/-- The real normed space structure on real `n × n` matrices given by `Matrix.normedSpace`. -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel σ-algebra on complex `n × n` C⋆-matrices. -/
local instance complexMS (n : ℕ) : MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance complexBS (n : ℕ) : BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance complexFD (n : ℕ) : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
local instance realFD (n : ℕ) : FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _
/-- The rational normed algebra structure on complex `n × n` C⋆-matrices, by restriction of
scalars from `ℂ`. -/
local instance ratNA (n : ℕ) : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem complex_exp_smul {n : ℕ} (θ : ℝ) (A : RealMatrix n) :
    NormedSpace.exp (θ • finiteComplexCStarMatrix A) =
      finiteComplexCStarMatrix (finiteMatrixExp (θ • A)) := by
  have hs : finiteComplexCStarMatrix (θ • A) = θ • finiteComplexCStarMatrix A :=
    map_smul realMatrixComplexificationCLM θ A
  have he : finiteComplexCStarMatrix (finiteMatrixExp (θ • A)) =
      NormedSpace.exp (finiteComplexCStarMatrix (θ • A)) :=
    finiteComplexCStarMatrix_finiteMatrixExp (θ • A)
  rw [hs] at he
  exact he.symm

/-- The complete real matrix log-MGF inequality for all actual spectral
logarithm images of the exponential means. All integrabilities and positivity
are derived; no scalar mean or moment assumption is required. -/
theorem real_log_mgf {n N : ℕ} (hn : 0 < n)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → RealMatrix n) (K : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ o ∂μ, RawSymmetric (X i o))
    (hb : ∀ i, ∀ᵐ o ∂μ, realMatrixOperatorNorm (X i o) ≤ K)
    (hind : iIndepFun X μ) (θ : ℝ) (hθ : 0 ≤ θ) :
    let M : Fin N → RealMatrix n := fun i => ∫ o, finiteMatrixExp (θ • X i o) ∂μ
    (∀ i, Integrable (fun o => finiteMatrixExp (θ • X i o)) μ) ∧
    (∀ i, RawPSD (M i) ∧ IsUnit (M i)) ∧
    Integrable (fun o => Real.exp (θ * largestEigenvalue (∑ i, X i o))) μ ∧
    (∃ L : Fin N → RealMatrix n, ∀ i, RawSpectralImage (M i) Real.log (L i)) ∧
    (∀ L : Fin N → RealMatrix n,
      (∀ i, RawSpectralImage (M i) Real.log (L i)) →
      (∫ o, Real.exp (θ * largestEigenvalue (∑ i, X i o)) ∂μ) ≤
        Matrix.trace (finiteMatrixExp (∑ i, L i))) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let Q : Fin N → Ω → CStarMatrix (Fin n) (Fin n) ℂ :=
    fun i o => finiteComplexCStarMatrix (X i o)
  let Y : Fin N → Ω → CStarMatrix (Fin n) (Fin n) ℂ := fun i o => θ • Q i o
  let M : Fin N → RealMatrix n := fun i => ∫ o, finiteMatrixExp (θ • X i o) ∂μ
  have hQm (i : Fin N) : Measurable (Q i) := realMatrixComplexificationCLM.continuous.measurable.comp (hm i)
  have hQs (i : Fin N) : ∀ᵐ o ∂μ, IsSelfAdjoint (Q i o) :=
    (hsym i).mono (fun _ h => finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ h)
  have hQb (i : Fin N) : ∀ᵐ o ∂μ, ‖Q i o‖ ≤ max K 0 := by
    filter_upwards [hb i] with o ho
    have hq : ‖Q i o‖ ≤ K := by
      simpa only [Q, norm_complexification_eq_real_operatorNorm] using ho
    exact hq.trans (le_max_left K 0)
  have hYm (i : Fin N) : Measurable (Y i) := (hQm i).const_smul θ
  have hYs (i : Fin N) : ∀ᵐ o ∂μ, IsSelfAdjoint (Y i o) :=
    (hQs i).mono (fun _ h => cstarMatrix_real_smul_isSelfAdjoint h θ)
  have hL : 0 ≤ θ * max K 0 := mul_nonneg hθ (le_max_right K 0)
  have hYb (i : Fin N) : ∀ᵐ o ∂μ, ‖Y i o‖ ≤ θ * max K 0 := by
    filter_upwards [hQb i] with o ho
    simpa only [Y, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ] using
      mul_le_mul_of_nonneg_left ho hθ
  have hYi : iIndepFun Y μ := hind.comp
    (fun _ A => θ • realMatrixComplexificationCLM A)
    (fun _ => realMatrixComplexificationCLM.continuous.measurable.const_smul θ)
  have hiComplex (i : Fin N) : Integrable (fun o => NormedSpace.exp (Y i o)) μ :=
    (bounded_exp_data μ (hQm i).aestronglyMeasurable (hQs i) hθ (le_max_right K 0) (hQb i)).1
  have hiReal (i : Fin N) : Integrable (fun o => finiteMatrixExp (θ • X i o)) μ := by
    have h := realPartCLM.integrable_comp (hiComplex i)
    apply h.congr
    filter_upwards [] with o
    change realPartCLM (NormedSpace.exp (θ • finiteComplexCStarMatrix (X i o))) = _
    rw [complex_exp_smul, realPart_complexification]
  have hMean (i : Fin N) : (∫ o, NormedSpace.exp (Y i o) ∂μ) = finiteComplexCStarMatrix (M i) := by
    have heq (o : Ω) : NormedSpace.exp (Y i o) = finiteComplexCStarMatrix (finiteMatrixExp (θ • X i o)) :=
      complex_exp_smul θ (X i o)
    simp_rw [heq]
    exact integral_complexification (hiReal i)
  have hRaw (i : Fin N) : ∀ᵐ o ∂μ, RawSymmetric (θ • X i o) := by
    filter_upwards [hsym i] with o ho
    intro r s
    change θ * X i o r s = θ * X i o s r
    rw [ho r s]
  have hM (i : Fin N) : RawPSD (M i) ∧ IsUnit (M i) := by
    have h := LiebJensen.integral_trace_exp_add_le μ
      (H := (0 : RealMatrix n)) (by intro r s; rfl) (hRaw i) (hiReal i)
    exact ⟨h.1, h.2.1⟩
  have hiScalar : Integrable (fun o => Real.exp (θ * largestEigenvalue (∑ i, X i o))) μ :=
    (finite_sum_largest_exponential_inputs hn μ X hm hsym hb hθ).2.2
  refine ⟨hiReal, hM, hiScalar, ?_, ?_⟩
  · have hex (i : Fin N) : ∃ L : RealMatrix n, RawSpectralImage (M i) Real.log L :=
      (existsUnique_spectralImage n (M i) Real.log (hM i).1.1).exists
    choose L hL using hex
    exact ⟨L, hL⟩
  · intro L hLog
    have hLogC (i : Fin N) : CFC.log (∫ o, NormedSpace.exp (Y i o) ∂μ) =
        finiteComplexCStarMatrix (L i) := by
      rw [hMean]
      change cfc (p := IsSelfAdjoint) Real.log (finiteComplexCStarMatrix (M i)) = _
      rw [← LogOrder.complex_cfc (M i) Real.log (hM i).1.1,
        ← LogOrder.image_eq_cfc (hLog i)]
    have hTrace := trace_mgf_finset_le μ Y hYm hYs hL hYb hYi Finset.univ (H := 0) (by simp)
    have hNative : (∫ o, trExp (∑ i, Y i o) ∂μ) ≤
        trExp (∑ i, CFC.log (∫ o, NormedSpace.exp (Y i o) ∂μ)) := by
      simpa only [zero_add] using hTrace
    have hsum (o : Ω) : (∑ i, Y i o) = θ • finiteComplexCStarMatrix (∑ i, X i o) := by
      change (∑ i, θ • realMatrixComplexificationCLM (X i o)) =
        θ • realMatrixComplexificationCLM (∑ i, X i o)
      rw [map_sum, Finset.smul_sum]
    have hsumMeas : Measurable (fun o => ∑ i, Y i o) :=
      Finset.measurable_sum Finset.univ (fun i _ => hYm i)
    have hsumBound : ∀ᵐ o ∂μ, ‖∑ i, Y i o‖ ≤ (N : ℝ) * (θ * max K 0) := by
      filter_upwards [ae_all_iff.mpr hYb] with o ho
      calc
        ‖∑ i, Y i o‖ ≤ ∑ i, ‖Y i o‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, θ * max K 0 := Finset.sum_le_sum (fun i _ => ho i)
        _ = (N : ℝ) * (θ * max K 0) := by simp
    have hiTrace : Integrable (fun o => trExp (∑ i, Y i o)) μ := by
      simpa only [zero_add] using integrable_trExp_add_of_bound μ 0 hsumMeas.aestronglyMeasurable hsumBound
    have hSymSum : ∀ᵐ o ∂μ, RawSymmetric (∑ i, X i o) := by
      filter_upwards [ae_all_iff.mpr hsym] with o ho
      intro r s
      simpa only [Matrix.sum_apply] using Finset.sum_congr rfl
        (fun i (_ : i ∈ Finset.univ) => ho i r s)
    have hFirst : (∫ o, Real.exp (θ * largestEigenvalue (∑ i, X i o)) ∂μ) ≤
        ∫ o, trExp (∑ i, Y i o) ∂μ := by
      apply integral_mono_ae hiScalar hiTrace
      filter_upwards [hSymSum] with o ho
      rw [hsum]
      exact exp_largest_le_trace hn ho θ
    have hRHS : trExp (∑ i, CFC.log (∫ o, NormedSpace.exp (Y i o) ∂μ)) =
        Matrix.trace (finiteMatrixExp (∑ i, L i)) := by
      simp_rw [hLogC]
      have hs : (∑ i, finiteComplexCStarMatrix (L i)) =
          finiteComplexCStarMatrix (∑ i, L i) := (map_sum realMatrixComplexificationCLM _ _).symm
      rw [hs]
      change (cstarMatrixTrace (NormedSpace.exp (finiteComplexCStarMatrix (∑ i, L i)))).re = _
      rw [cstarMatrixTrace_normed_exp_finiteComplexCStarMatrix_re]
      rfl
    exact hFirst.trans (hNative.trans_eq hRHS)

end NumStability.HDP.Matrix.RealSpectral.LogMGF
