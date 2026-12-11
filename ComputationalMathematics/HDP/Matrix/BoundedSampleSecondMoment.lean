import ComputationalMathematics.HDP.Matrix.CenteredRankOneVariance
import ComputationalMathematics.HDP.Matrix.BernsteinExpectation
import ComputationalMathematics.HDP.Matrix.OperatorNorm
import Mathlib.Tactic

/-!
# Expected sample second-moment error for bounded independent vectors

Common actual outer means and an almost-sure squared-norm bound give a
trace-scale estimate with constant24 and no additional dimension factor.
Centered summand data and matrix variance bounds are derived from those inputs.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.BoundedSampleSecondMoment
open NumStability
open NumStability.HDP.Matrix.RankOneSamples
open NumStability.HDP.Matrix.RankOneMoments
open NumStability.HDP.Matrix.RealSpectral
open NumStability.HDP.Matrix.CenteredRankOneVariance
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.Tail

/-- The Borel σ-algebra on real square matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

lemma operatorNorm_nonneg {n : ℕ} (A : Mat n) : 0 ≤ realMatrixOperatorNorm A :=
  norm_nonneg (realMatrixContinuousLinearMap A)

lemma operatorNorm_sub_le {n : ℕ} (A B : Mat n) :
    realMatrixOperatorNorm (A - B) ≤ realMatrixOperatorNorm A + realMatrixOperatorNorm B := by
  calc
    realMatrixOperatorNorm (A - B) =
        ‖finiteComplexCStarMatrix A - finiteComplexCStarMatrix B‖ := by
      rw [← norm_complexification_eq_real_operatorNorm, complex_sub]
    _ ≤ ‖finiteComplexCStarMatrix A‖ + ‖finiteComplexCStarMatrix B‖ := norm_sub_le _ _
    _ = realMatrixOperatorNorm A + realMatrixOperatorNorm B := by
      simp only [norm_complexification_eq_real_operatorNorm]

/-- All needed one-sample centered data are derived from an actual bound and mean. -/
lemma centered_sample_data {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec n) (hm : Measurable X)
    {M : ℝ} (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ M)
    (S : Mat n) (hmean : meanOuter μ X = S) :
    Measurable (fun ω => outer (X ω) - S) ∧
    Integrable (fun ω => outer (X ω) - S) μ ∧
    Integrable (fun ω => (outer (X ω) - S) * (outer (X ω) - S)) μ ∧
    (∀ ω, RawSymmetric (outer (X ω) - S)) ∧
    (∫ ω, outer (X ω) - S ∂μ) = 0 ∧
    (∀ᵐ ω ∂μ, realMatrixOperatorNorm (outer (X ω) - S) ≤ M + realMatrixOperatorNorm S) ∧
    realMatrixOperatorNorm (∫ ω, (outer (X ω) - S) * (outer (X ω) - S) ∂μ) ≤
      M * realMatrixOperatorNorm S := by
  obtain ⟨_, hAi, _, hZi, _, hS, _, _, _, hV⟩ :=
    centered_outer_variance_of_bound μ X hm hb
  rw [hmean] at hZi hS
  have hmap : Measurable (fun x : Vec n => outer x - S) := by
    unfold outer
    fun_prop
  refine ⟨hmap.comp hm, hAi.sub (integrable_const S), hZi, ?_, ?_, ?_, ?_⟩
  · intro ω i j
    change outer (X ω) i j - S i j = outer (X ω) j i - S j i
    rw [(rawPSD_outer (X ω)).1 i j, hS.1 i j]
  · have hsub := integral_sub hAi (integrable_const S)
    rw [hsub]
    have hc : (∫ _ : Ω, S ∂μ) = S := by simp
    rw [hc]
    change meanOuter μ X - S = 0
    rw [hmean, sub_self]
  · filter_upwards [hb] with ω hω
    calc
      realMatrixOperatorNorm (outer (X ω) - S) ≤
          realMatrixOperatorNorm (outer (X ω)) + realMatrixOperatorNorm S := operatorNorm_sub_le _ _
      _ = ‖X ω‖ ^ 2 + realMatrixOperatorNorm S := by rw [norm_outer]
      _ ≤ M + realMatrixOperatorNorm S := add_le_add hω le_rfl
  · simpa only [varianceOuter, hmean] using hV

/-- Positive-sample-size identity, proved in coordinates to avoid normed-ring assumptions. -/
lemma sample_error_eq_scaled_centered_sum {n N : ℕ} (hN : 0 < N)
    (A : Fin N → Mat n) (S : Mat n) :
    (N : ℝ)⁻¹ • (∑ i : Fin N, A i) - S =
      (N : ℝ)⁻¹ • (∑ i : Fin N, (A i - S)) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  ext a b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hNr]

/-- Trace-scale expected sample-second-moment error for mutually independent bounded vectors.
The common actual outer mean is the only common-law datum; no extra dimension factor occurs. -/
theorem expected_sample_second_moment_error_le {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xi : Fin N → Ω → Vec n) (hm : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi μ) (S : Mat n)
    (hmean : ∀ i, meanOuter μ (Xi i) = S) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Xi i ω‖ ^ 2 ≤ M) :
    Integrable (fun ω => realMatrixOperatorNorm
      ((N : ℝ)⁻¹ • (∑ i : Fin N, outer (Xi i ω)) - S)) μ ∧
    (∫ ω, realMatrixOperatorNorm
      ((N : ℝ)⁻¹ • (∑ i : Fin N, outer (Xi i ω)) - S) ∂μ) ≤
      (24 / (N : ℝ)) *
        (Real.sqrt ((N : ℝ) * M * realMatrixOperatorNorm S) *
            Real.sqrt (1 + Real.log (n : ℝ)) +
          (M + realMatrixOperatorNorm S) * (1 + Real.log (n : ℝ))) := by
  let Z : Fin N → Ω → Mat n := fun i ω => outer (Xi i ω) - S
  let v : ℝ := realMatrixOperatorNorm (∑ i : Fin N, ∫ ω, Z i ω * Z i ω ∂μ)
  have hdata (i : Fin N) := centered_sample_data μ (Xi i) (hm i) (hb i) S (hmean i)
  have hmZ : ∀ i, Measurable (Z i) := fun i => (hdata i).1
  have hsymZ : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, Z i ω a b = Z i ω b a := by
    intro i
    obtain ⟨_, _, _, hs, _, _, _⟩ := hdata i
    exact Filter.Eventually.of_forall hs
  have hmeanZ : ∀ i, (∫ ω, Z i ω ∂μ) = 0 := by
    intro i
    obtain ⟨_, _, _, _, hz, _, _⟩ := hdata i
    exact hz
  have hbZ : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (Z i ω) ≤ M + realMatrixOperatorNorm S := by
    intro i
    obtain ⟨_, _, _, _, _, h, _⟩ := hdata i
    exact h
  have hvEach : ∀ i, realMatrixOperatorNorm (∫ ω, Z i ω * Z i ω ∂μ) ≤
      M * realMatrixOperatorNorm S := by
    intro i
    obtain ⟨_, _, _, _, _, _, h⟩ := hdata i
    exact h
  have hmap : Measurable (fun x : Vec n => outer x - S) := by
    unfold outer
    fun_prop
  have hindZ : iIndepFun Z μ := by
    simpa only [Function.comp_def, Z] using hind.comp (fun _ => fun x : Vec n => outer x - S)
      (fun _ => hmap)
  have hR : 0 ≤ M + realMatrixOperatorNorm S := add_nonneg hM (operatorNorm_nonneg S)
  have hBern := BernsteinExpectation.expected_real_symmetric_sum_norm_le hn μ Z hmZ
    hsymZ hmeanZ hR hbZ hindZ
  have hv : v ≤ (N : ℝ) * M * realMatrixOperatorNorm S := by
    calc
      v ≤ ∑ i : Fin N, realMatrixOperatorNorm (∫ ω, Z i ω * Z i ω ∂μ) :=
        realMatrixOperatorNorm_sum_le _
      _ ≤ ∑ _i : Fin N, M * realMatrixOperatorNorm S :=
        Finset.sum_le_sum (fun i _ => hvEach i)
      _ = (N : ℝ) * M * realMatrixOperatorNorm S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hsqrt := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv)
    (Real.sqrt_nonneg (1 + Real.log (n : ℝ)))
  have hExpected : (∫ ω, realMatrixOperatorNorm (∑ i : Fin N, Z i ω) ∂μ) ≤
      24 * (Real.sqrt ((N : ℝ) * M * realMatrixOperatorNorm S) *
        Real.sqrt (1 + Real.log (n : ℝ)) +
        (M + realMatrixOperatorNorm S) * (1 + Real.log (n : ℝ))) := by
    exact hBern.2.trans (mul_le_mul_of_nonneg_left (add_le_add hsqrt le_rfl) (by norm_num))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hscale : 0 ≤ (N : ℝ)⁻¹ := le_of_lt (inv_pos.mpr hNpos)
  have herror (ω : Ω) : realMatrixOperatorNorm
      ((N : ℝ)⁻¹ • (∑ i : Fin N, outer (Xi i ω)) - S) =
      (N : ℝ)⁻¹ * realMatrixOperatorNorm (∑ i : Fin N, Z i ω) := by
    simpa only [Z, real_operatorNorm_smul, abs_of_nonneg hscale] using
      congrArg (fun A : Mat n => realMatrixOperatorNorm A)
        (sample_error_eq_scaled_centered_sum hN (fun i : Fin N => outer (Xi i ω)) S)
  refine ⟨?_, ?_⟩
  · have h := hBern.1.const_mul (N : ℝ)⁻¹
    simpa only [herror] using h
  · simp_rw [herror]
    rw [integral_const_mul]
    calc
      (N : ℝ)⁻¹ * (∫ ω, realMatrixOperatorNorm (∑ i : Fin N, Z i ω) ∂μ) ≤
          (N : ℝ)⁻¹ * (24 * (Real.sqrt ((N : ℝ) * M * realMatrixOperatorNorm S) *
            Real.sqrt (1 + Real.log (n : ℝ)) +
            (M + realMatrixOperatorNorm S) * (1 + Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hExpected hscale
      _ = (24 / (N : ℝ)) *
          (Real.sqrt ((N : ℝ) * M * realMatrixOperatorNorm S) *
            Real.sqrt (1 + Real.log (n : ℝ)) +
            (M + realMatrixOperatorNorm S) * (1 + Real.log (n : ℝ))) := by
        rw [div_eq_mul_inv]
        ring

end NumStability.HDP.Matrix.BoundedSampleSecondMoment
