import ComputationalMathematics.HDP.Matrix.CovarianceMomentSteps
import ComputationalMathematics.HDP.Matrix.BernsteinExpectation
import ComputationalMathematics.HDP.Matrix.OperatorNormIntegrability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Expected covariance error from a direct centered bound

An arbitrary bound on the centered outer matrix gives the actual iid matrix
data, exact variance scaling and normalized expected error. One absolute
coefficient absorbs the logarithms for n at least two. The population vector
needs no RMS bound or zero mean; zero bounds and singular means are retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.CovarianceBernsteinApplication
open NumStability
open RankOneSamples RankOneMoments RealSpectral CenteredRankOneVariance
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

/-- The real normed space structure `Matrix.normedSpace` on real `n × n` matrices. -/
local instance realMatrixNormedSpace {n : ℕ} : NormedSpace ℝ (Mat n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- Actual matrix Bernstein data, with the logarithms absorbed using n≥2.
The variance is the norm of the actual sum of expected matrix squares. -/
theorem matrix_sum_expectation_log_bound {n : ℕ} (hn : 2 ≤ n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Z : κ → Ω → Mat n) (hm : ∀ i, Measurable (Z i))
    (hsym : ∀ i, ∀ᵐ ω ∂Q, RawSymmetric (Z i ω))
    (hmean : ∀ i, (∫ ω, Z i ω ∂Q) = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, ∀ᵐ ω ∂Q, realMatrixOperatorNorm (Z i ω) ≤ M)
    (hind : iIndepFun Z Q) :
    let v : ℝ := realMatrixOperatorNorm (∑ i, ∫ ω, (Z i ω) ^ 2 ∂Q)
    Integrable (fun ω => realMatrixOperatorNorm (∑ i, Z i ω)) Q ∧
      (∫ ω, realMatrixOperatorNorm (∑ i, Z i ω) ∂Q) ≤
        96 * (Real.sqrt v * Real.sqrt (Real.log (n : ℝ)) + M * Real.log (n : ℝ)) := by
  let v : ℝ := realMatrixOperatorNorm (∑ i, ∫ ω, (Z i ω) ^ 2 ∂Q)
  have hn0 : 0 < n := by omega
  have hBern := BernsteinExpectation.expected_real_symmetric_sum_norm_le
    hn0 Q Z hm hsym hmean hM hb hind
  have hBernBound : (∫ ω, realMatrixOperatorNorm (∑ i, Z i ω) ∂Q) ≤
      24 * (Real.sqrt v * Real.sqrt (1 + Real.log (n : ℝ)) +
        M * (1 + Real.log (n : ℝ))) := by
    simpa only [v, pow_two] using hBern.2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog2 := Real.log_two_gt_d9
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2
    linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hU : 1 + Real.log (n : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith
  have hroot : Real.sqrt (1 + Real.log (n : ℝ)) ≤
      2 * Real.sqrt (Real.log (n : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hlog0]
  have hfirst := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg v)
  have hsecond := mul_le_mul_of_nonneg_left hU hM
  refine ⟨hBern.1, hBernBound.trans ?_⟩
  nlinarith [mul_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg (Real.log (n : ℝ))),
    mul_nonneg hM hlog0]

/-- Finite population second moment and the actual centered bound give all
needed population moments and symmetry, including zero M and singular means. -/
theorem population_centered_data_of_bound {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Vec n) (hX : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P) {M : ℝ}
    (hb : ∀ᵐ ω ∂P, realMatrixOperatorNorm (outer (X ω) - meanOuter P X) ≤ M) :
    0 ≤ M ∧
    Integrable (fun ω => outer (X ω)) P ∧
    RawPSD (meanOuter P X) ∧
    Measurable (fun ω => outer (X ω) - meanOuter P X) ∧
    Integrable (fun ω => outer (X ω) - meanOuter P X) P ∧
    Integrable (fun ω => (outer (X ω) - meanOuter P X) ^ 2) P ∧
    (∀ ω, RawSymmetric (outer (X ω) - meanOuter P X)) ∧
    (∫ ω, outer (X ω) - meanOuter P X ∂P) = 0 := by
  obtain ⟨hAi, hS, _, _, _⟩ := CovarianceEstimation.population_moment_data P X hX h2
  have hM : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := hb.exists
    exact (norm_nonneg (realMatrixContinuousLinearMap _)).trans hω
  have hmap : Measurable (fun x : Vec n => outer x - meanOuter P X) := by
    unfold outer
    fun_prop
  have hmZ := hmap.comp hX
  obtain ⟨hZi, hZ2i⟩ := bounded_real_integrable P hmZ hM hb
  have hsym : ∀ ω, RawSymmetric (outer (X ω) - meanOuter P X) := by
    intro ω i j
    change outer (X ω) i j - meanOuter P X i j =
      outer (X ω) j i - meanOuter P X j i
    rw [(rawPSD_outer (X ω)).1 i j, hS.1 i j]
  have hmean : (∫ ω, outer (X ω) - meanOuter P X ∂P) = 0 := by
    rw [integral_sub hAi (integrable_const (meanOuter P X))]
    have hc : (∫ _ : Ω, meanOuter P X ∂P) = meanOuter P X := by simp
    rw [hc]
    change meanOuter P X - meanOuter P X = 0
    exact sub_self _
  exact ⟨hM, hAi, hS, hmZ, hZi, by simpa only [pow_two] using! hZ2i, hsym, hmean⟩

/-- Full vector iid data with an arbitrary direct centered bound give the
actual variance identity, exact estimator equality, and the constant96 bound.
There is no RMS/K or desired variance/error hypothesis. -/
theorem expected_iid_covariance_error_of_centered_bound {n m : ℕ}
    (hn : 2 ≤ n) (hmpos : 0 < m)
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs) [IsProbabilityMeasure Q]
    (X : Ω → Vec n) (hX : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (Xi : Fin m → Ωs → Vec n) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi Q) (hid : ∀ i, IdentDistrib (Xi i) X Q P)
    {M : ℝ}
    (hb : ∀ᵐ ω ∂P, realMatrixOperatorNorm (outer (X ω) - meanOuter P X) ≤ M) :
    let S : Mat n := meanOuter P X
    let A : Ω → Mat n := fun ω => outer (X ω)
    let Zpop : Ω → Mat n := fun ω => A ω - S
    let Z : Fin m → Ωs → Mat n := fun i ω => outer (Xi i ω) - S
    let error : Ωs → ℝ := fun ω => realMatrixOperatorNorm
      ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (Xi i ω)) - S)
    let sumNorm : Ωs → ℝ := fun ω => realMatrixOperatorNorm (∑ i : Fin m, Z i ω)
    let V : Mat n := ∫ ω, (Zpop ω) ^ 2 ∂P
    let v : ℝ := realMatrixOperatorNorm (∑ i : Fin m, ∫ ω, (Z i ω) ^ 2 ∂Q)
    let sigma : ℝ := Real.sqrt v
    0 ≤ M ∧ Integrable A P ∧ Integrable Zpop P ∧
    Integrable (fun ω => (Zpop ω) ^ 2) P ∧
    (∀ i, Integrable (Z i) Q) ∧
    (∀ i, Integrable (fun ω => (Z i ω) ^ 2) Q) ∧
    (∀ i, (∫ ω, Z i ω ∂Q) = 0) ∧
    (∀ i ω, RawSymmetric (Z i ω)) ∧
    iIndepFun Z Q ∧ (∀ i, IdentDistrib (Z i) Zpop Q P) ∧
    (∀ i, ∀ᵐ ω ∂Q, realMatrixOperatorNorm (Z i ω) ≤ M) ∧
    Integrable error Q ∧ Integrable sumNorm Q ∧
    0 ≤ sigma ∧ sigma ^ 2 = v ∧
    v = (m : ℝ) * realMatrixOperatorNorm V ∧
    (∫ ω, error ω ∂Q) = (m : ℝ)⁻¹ * (∫ ω, sumNorm ω ∂Q) ∧
    (∫ ω, error ω ∂Q) ≤ (96 / (m : ℝ)) *
      (sigma * Real.sqrt (Real.log (n : ℝ)) + M * Real.log (n : ℝ)) := by
  let S : Mat n := meanOuter P X
  let A : Ω → Mat n := fun ω => outer (X ω)
  let Zpop : Ω → Mat n := fun ω => A ω - S
  let Z : Fin m → Ωs → Mat n := fun i ω => outer (Xi i ω) - S
  let error : Ωs → ℝ := fun ω => realMatrixOperatorNorm
    ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (Xi i ω)) - S)
  let sumNorm : Ωs → ℝ := fun ω => realMatrixOperatorNorm (∑ i : Fin m, Z i ω)
  let V : Mat n := ∫ ω, (Zpop ω) ^ 2 ∂P
  let v : ℝ := realMatrixOperatorNorm (∑ i : Fin m, ∫ ω, (Z i ω) ^ 2 ∂Q)
  let sigma : ℝ := Real.sqrt v
  obtain ⟨hM, hAi, hS, _, hiPop, hiPop2, _, hmeanPop⟩ :=
    population_centered_data_of_bound P X hX h2 hb
  have hmap : Measurable (fun x : Vec n => outer x - S) := by
    unfold outer
    fun_prop
  have hmZ : ∀ i, Measurable (Z i) := fun i => hmap.comp (hXi i)
  have hlawZ (i : Fin m) : IdentDistrib (Z i) Zpop Q P :=
    (hid i).comp hmap
  have hiZ (i : Fin m) : Integrable (Z i) Q :=
    (hlawZ i).symm.integrable_snd hiPop
  have hmeanZ (i : Fin m) : (∫ ω, Z i ω ∂Q) = 0 := by
    rw [(hlawZ i).integral_eq]
    exact hmeanPop
  have hsymZ : ∀ i ω, RawSymmetric (Z i ω) := by
    intro i ω a b
    change outer (Xi i ω) a b - S a b = outer (Xi i ω) b a - S b a
    dsimp only [S]
    rw [(rawPSD_outer (Xi i ω)).1 a b, hS.1 a b]
  have hindZ : iIndepFun Z Q := by
    simpa only [Function.comp_def, Z] using
      hind.comp (fun _ => fun x : Vec n => outer x - S) (fun _ => hmap)
  have hset : MeasurableSet {B : Mat n | realMatrixOperatorNorm B ≤ M} :=
    measurableSet_le (continuous_realMatrixOperatorNorm n n).borel_measurable measurable_const
  have hbZ (i : Fin m) : ∀ᵐ ω ∂Q, realMatrixOperatorNorm (Z i ω) ≤ M :=
    (hlawZ i).symm.ae_snd hset hb
  have hiPopProduct : Integrable (fun ω => (outer (X ω) - meanOuter P X) *
      (outer (X ω) - meanOuter P X)) P := by
    simpa only [pow_two] using hiPop2
  have hmoment := CovarianceMomentSteps.centered_square_moment_of_identDistrib
    P Q X Xi hid hiPopProduct
  have hiZ2 (i : Fin m) : Integrable (fun ω => (Z i ω) ^ 2) Q := by
    simpa only [Z, S, pow_two] using hmoment.1 i
  have hvar : v = (m : ℝ) * realMatrixOperatorNorm V := by
    simpa only [v, V, Z, Zpop, A, S, varianceOuter, pow_two, Fintype.card_fin]
      using hmoment.2.2
  have hsymZAe : ∀ i, ∀ᵐ ω ∂Q, RawSymmetric (Z i ω) :=
    fun i => Filter.Eventually.of_forall (hsymZ i)
  have hBern := matrix_sum_expectation_log_bound hn Q Z hmZ hsymZAe hmeanZ hM hbZ hindZ
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hscale : 0 ≤ (m : ℝ)⁻¹ := (inv_pos.mpr hmreal).le
  have herror (ω : Ωs) : error ω = (m : ℝ)⁻¹ * sumNorm ω := by
    simpa only [error, sumNorm, Z, real_operatorNorm_smul, abs_of_nonneg hscale] using
      congrArg (fun B : Mat n => realMatrixOperatorNorm B)
        (BoundedSampleSecondMoment.sample_error_eq_scaled_centered_sum hmpos
          (fun i : Fin m => outer (Xi i ω)) S)
  have herrorFun : error = (fun ω => (m : ℝ)⁻¹ * sumNorm ω) := funext herror
  have hiError : Integrable error Q := by
    rw [herrorFun]
    exact hBern.1.const_mul _
  have heq : (∫ ω, error ω ∂Q) = (m : ℝ)⁻¹ * (∫ ω, sumNorm ω ∂Q) := by
    rw [herrorFun, integral_const_mul]
  have hExpected : (∫ ω, error ω ∂Q) ≤ (96 / (m : ℝ)) *
      (sigma * Real.sqrt (Real.log (n : ℝ)) + M * Real.log (n : ℝ)) := by
    calc
      (∫ ω, error ω ∂Q) = (m : ℝ)⁻¹ * (∫ ω, sumNorm ω ∂Q) := heq
      _ ≤ (m : ℝ)⁻¹ * (96 *
          (Real.sqrt v * Real.sqrt (Real.log (n : ℝ)) + M * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hBern.2 hscale
      _ = (96 / (m : ℝ)) *
          (sigma * Real.sqrt (Real.log (n : ℝ)) + M * Real.log (n : ℝ)) := by
        dsimp only [sigma]
        rw [div_eq_mul_inv]
        ring
  have hv0 : 0 ≤ v := norm_nonneg (realMatrixContinuousLinearMap _)
  exact ⟨hM, hAi, hiPop, hiPop2, hiZ, hiZ2, hmeanZ, hsymZ, hindZ, hlawZ,
    hbZ, hiError, hBern.1, Real.sqrt_nonneg v, Real.sq_sqrt hv0, hvar, heq, hExpected⟩

end NumStability.HDP.Matrix.CovarianceBernsteinApplication
