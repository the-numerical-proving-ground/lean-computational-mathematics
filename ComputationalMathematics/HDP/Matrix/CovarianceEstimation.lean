import ComputationalMathematics.HDP.Matrix.BoundedSampleSecondMoment
import ComputationalMathematics.HDP.Matrix.CenteredRankOneVariance
import ComputationalMathematics.HDP.Vector.SecondMomentTrace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

/-!
# Covariance estimation for bounded independent samples

Finite population second moments give actual trace and operator-norm bounds.
Equality of vector laws transports the population mean outer product and its
almost-sure bound to samples on another probability space. Their expected
uncentered second-moment error has the logarithmic rate with constant192.
-/


noncomputable section
namespace NumStability.HDP.Matrix.CovarianceEstimation

lemma trace_scale_rate_le_192 {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {K t r : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r) (hrt : r ≤ t)
    (htr : t ≤ (n : ℝ) * r) :
    (24 / (m : ℝ)) *
        (Real.sqrt ((m : ℝ) * (K ^ 2 * t) * r) * Real.sqrt (1 + Real.log (n : ℝ)) +
          (K ^ 2 * t + r) * (1 + Real.log (n : ℝ))) ≤
      192 * (Real.sqrt (K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)) +
        K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)) * r := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 ≤ (m : ℝ) := hmpos.le
  have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have ht0 : 0 ≤ t := hr.trans hrt
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog2 := Real.log_two_gt_d9
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2
    linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hU0 : 0 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hU : 1 + Real.log (n : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith
  have hM0 : 0 ≤ K ^ 2 * t := mul_nonneg (sq_nonneg K) ht0
  have hM : K ^ 2 * t ≤ K ^ 2 * (n : ℝ) * r := by
    nlinarith [mul_le_mul_of_nonneg_left htr (sq_nonneg K)]
  have hrtM : r ≤ K ^ 2 * t := by
    have h := mul_le_mul_of_nonneg_right hK2 ht0
    nlinarith
  have hR : K ^ 2 * t + r ≤ 2 * (K ^ 2 * (n : ℝ) * r) := by linarith
  let B : ℝ := K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hrootLog : Real.sqrt (1 + Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hlog0]
  have hrootM : Real.sqrt ((m : ℝ) * (K ^ 2 * t) * r) ≤
      Real.sqrt ((m : ℝ) * (K ^ 2 * (n : ℝ) * r) * r) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hm0) hr
  have hrootR : Real.sqrt ((m : ℝ) * (K ^ 2 * (n : ℝ) * r) * r) =
      Real.sqrt ((m : ℝ) * K ^ 2 * (n : ℝ)) * r := by
    rw [show (m : ℝ) * (K ^ 2 * (n : ℝ) * r) * r =
      ((m : ℝ) * K ^ 2 * (n : ℝ)) * r ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
  have hrootN : Real.sqrt ((m : ℝ) * K ^ 2 * (n : ℝ) * Real.log (n : ℝ)) =
      (m : ℝ) * Real.sqrt B := by
    have he : (m : ℝ) * K ^ 2 * (n : ℝ) * Real.log (n : ℝ) = (m : ℝ) ^ 2 * B := by
      dsimp [B]
      field_simp [hmne]
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hm0]
  have hfirst : Real.sqrt ((m : ℝ) * (K ^ 2 * t) * r) *
      Real.sqrt (1 + Real.log (n : ℝ)) ≤ 2 * (m : ℝ) * Real.sqrt B * r := by
    calc
      _ ≤ Real.sqrt ((m : ℝ) * (K ^ 2 * (n : ℝ) * r) * r) *
          (2 * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul hrootM hrootLog (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * r * Real.sqrt ((m : ℝ) * K ^ 2 * (n : ℝ) * Real.log (n : ℝ)) := by
        rw [hrootR, Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ) * K ^ 2 * (n : ℝ))]
        ring
      _ = _ := by rw [hrootN]; ring
  have hsecond : (K ^ 2 * t + r) * (1 + Real.log (n : ℝ)) ≤
      8 * (m : ℝ) * B * r := by
    calc
      _ ≤ (2 * (K ^ 2 * (n : ℝ) * r)) * (4 * Real.log (n : ℝ)) :=
        mul_le_mul hR hU hU0 (by positivity)
      _ = _ := by dsimp [B]; field_simp [hmne]; ring
  calc
    _ ≤ (24 / (m : ℝ)) *
        (2 * (m : ℝ) * Real.sqrt B * r + 8 * (m : ℝ) * B * r) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = 48 * Real.sqrt B * r + 192 * B * r := by field_simp [hmne]; ring
    _ ≤ 192 * (Real.sqrt B + B) * r := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg B) hr]

end NumStability.HDP.Matrix.CovarianceEstimation



noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.CovarianceEstimation
open NumStability
open NumStability.HDP.Matrix.RankOneSamples
open NumStability.HDP.Matrix.RankOneMoments
open NumStability.HDP.Matrix.RealSpectral
open NumStability.HDP.Matrix.CenteredRankOneVariance
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.Tail

/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

lemma diagonal_le_operatorNorm {n : ℕ} (S : Mat n) (i : Fin n) :
    S i i ≤ realMatrixOperatorNorm S := by
  let e : Vec n := EuclideanSpace.single i 1
  let T := realMatrixContinuousLinearMap S
  have he : ‖e‖ = 1 := by simp [e]
  have hentry : (T e) i = S i i := by
    change (Matrix.toEuclideanLin S (EuclideanSpace.single i (1 : ℝ))) i = S i i
    change (Matrix.mulVec S (Pi.single i (1 : ℝ))) i = S i i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  calc
    S i i ≤ |S i i| := le_abs_self _
    _ = ‖(T e) i‖ := by rw [hentry, Real.norm_eq_abs]
    _ ≤ ‖T e‖ := PiLp.norm_apply_le (T e) i
    _ ≤ realMatrixOperatorNorm S := by
      simpa only [he, mul_one, T, realMatrixOperatorNorm] using T.le_opNorm e

/-- The upper trace bound is valid for every real matrix and includes n=0. -/
lemma trace_le_dim_mul_operatorNorm {n : ℕ} (S : Mat n) :
    Matrix.trace S ≤ (n : ℝ) * realMatrixOperatorNorm S := by
  calc
    Matrix.trace S = ∑ i : Fin n, S i i := rfl
    _ ≤ ∑ _i : Fin n, realMatrixOperatorNorm S :=
      Finset.sum_le_sum (fun i _ => diagonal_le_operatorNorm S i)
    _ = (n : ℝ) * realMatrixOperatorNorm S := by simp

/-- Genuine finite moments give actual PSD population and both exact trace comparisons. -/
lemma population_moment_data {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Vec n) (hm : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P) :
    Integrable (fun ω => outer (X ω)) P ∧
    RawPSD (meanOuter P X) ∧
    Matrix.trace (meanOuter P X) = ∫ ω, ‖X ω‖ ^ 2 ∂P ∧
    realMatrixOperatorNorm (meanOuter P X) ≤ Matrix.trace (meanOuter P X) ∧
    Matrix.trace (meanOuter P X) ≤ (n : ℝ) * realMatrixOperatorNorm (meanOuter P X) := by
  have hLp : MemLp X 2 P := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 h2
  have hcoord (i : Fin n) : MemLp (fun ω => X ω i) 2 P := by
    exact hLp.continuousLinearMap_comp
      (PiLp.proj 2 (fun _ : Fin n => ℝ) i : Vec n →L[ℝ] ℝ)
  have hAi : Integrable (fun ω => outer (X ω)) P := by
    apply integrable_pi_iff.2
    intro i
    apply integrable_pi_iff.2
    intro j
    change Integrable (fun ω => X ω i * X ω j) P
    exact (hcoord i).integrable_mul (hcoord j)
  have hPSD : RawPSD (meanOuter P X) := by
    apply rawPSD_integral hAi
    exact Filter.Eventually.of_forall fun ω => rawPSD_outer (X ω)
  have htrace : Matrix.trace (meanOuter P X) = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
    rw [meanOuter_eq_secondMomentMatrix P X hAi]
    simpa only [WithLp.toLp_ofLp] using
      (NumStability.HDP.Vector.SecondMomentTrace.trace_eq_integral_squared_norm
        (fun i ω => X ω i) hcoord).2
  have hnorm : realMatrixOperatorNorm (meanOuter P X) ≤ Matrix.trace (meanOuter P X) := by
    rw [htrace]
    calc
      realMatrixOperatorNorm (meanOuter P X) =
          ‖∫ ω, finiteComplexCStarMatrix (outer (X ω)) ∂P‖ := by
        rw [integral_complexification hAi, norm_complexification_eq_real_operatorNorm]
        rfl
      _ ≤ ∫ ω, ‖finiteComplexCStarMatrix (outer (X ω))‖ ∂P :=
        norm_integral_le_integral_norm _
      _ = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
        simp_rw [norm_complexification_eq_real_operatorNorm, norm_outer]
  exact ⟨hAi, hPSD, htrace, hnorm, trace_le_dim_mul_operatorNorm _⟩

lemma population_bound_to_trace_square {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Vec n) (hm : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P) (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, ‖X ω‖ ^ 2 ≤ K ^ 2 * Matrix.trace (meanOuter P X) := by
  obtain ⟨_, _, htrace, _, _⟩ := population_moment_data P X hm h2
  have hE : 0 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hK0 : 0 ≤ K := by linarith
  filter_upwards [hb] with ω hω
  have hs := (sq_le_sq₀ (norm_nonneg (X ω))
    (mul_nonneg hK0 (Real.sqrt_nonneg _))).2 hω
  rw [htrace]
  simpa only [mul_pow, Real.sq_sqrt hE] using hs

/-- Actual vector-law equality transports both finite outer means and the AE population bound. -/
lemma iid_outer_mean_and_bound {n m : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) (Q : Measure Ωs) (X : Ω → Vec n)
    (Xi : Fin m → Ωs → Vec n) (hm : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (hid : ∀ i, IdentDistrib (Xi i) X Q P) (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) :
    (∀ i, Integrable (fun ω => outer (Xi i ω)) Q) ∧
    (∀ i, meanOuter Q (Xi i) = meanOuter P X) ∧
    (∀ i, ∀ᵐ ω ∂Q, ‖Xi i ω‖ ^ 2 ≤ K ^ 2 * Matrix.trace (meanOuter P X)) := by
  obtain ⟨hAi, _, _, _, _⟩ := population_moment_data P X hm h2
  have houter : Measurable (outer : Vec n → Mat n) := by unfold outer; fun_prop
  have hlaw (i : Fin m) : IdentDistrib (fun ω => outer (Xi i ω)) (fun ω => outer (X ω)) Q P :=
    (hid i).comp houter
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (hlaw i).symm.integrable_snd hAi
  · intro i
    exact (hlaw i).integral_eq
  · intro i
    have hp := population_bound_to_trace_square P X hm h2 K hK hb
    have hset : MeasurableSet {x : Vec n | ‖x‖ ^ 2 ≤ K ^ 2 * Matrix.trace (meanOuter P X)} := by
      apply measurableSet_le
      · fun_prop
      · exact measurable_const
    exact (hid i).symm.ae_snd hset hp

end NumStability.HDP.Matrix.CovarianceEstimation


noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.CovarianceEstimation
open NumStability
open NumStability.HDP.Matrix.RankOneSamples
open NumStability.HDP.Matrix.CenteredRankOneVariance

/-- Generic true-vector-iid estimate with explicit universal constant192 and the
exact logarithmic rate, using only the original population/sample data. -/
@[nolint unusedArguments]
theorem expected_iid_secondMoment_error_le_192 {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs) [IsProbabilityMeasure Q]
    (X : Ω → Vec n) (hX : Measurable X) (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P))
    (Xi : Fin m → Ωs → Vec n) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi Q) (hid : ∀ i, IdentDistrib (Xi i) X Q P) :
    let Sigma : Mat n := NumStability.HDP.Vector.Covariance.secondMomentMatrix P (fun j ω => X ω j)
    let error : Ωs → ℝ := fun ω => realMatrixOperatorNorm
      ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (Xi i ω)) - Sigma)
    Integrable error Q ∧ (∫ ω, error ω ∂Q) ≤
      192 * (Real.sqrt (K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)) +
        K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)) * realMatrixOperatorNorm Sigma := by
  let S : Mat n := meanOuter P X
  obtain ⟨hAi, hPSD, htrace, hlower, hupper⟩ := population_moment_data P X hX h2
  have hS0 : 0 ≤ realMatrixOperatorNorm S := norm_nonneg (realMatrixContinuousLinearMap S)
  have hT0 : 0 ≤ Matrix.trace S := hS0.trans hlower
  let M : ℝ := K ^ 2 * Matrix.trace S
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg K) hT0
  obtain ⟨hXiInt, hXiMean, hXiBound⟩ := iid_outer_mean_and_bound P Q X Xi hX h2 hid K hK hb
  have hn0 : 0 < n := by omega
  have hExpected := NumStability.HDP.Matrix.BoundedSampleSecondMoment.expected_sample_second_moment_error_le
    hn0 hm Q Xi hXi hind S hXiMean hM hXiBound
  have hRate := trace_scale_rate_le_192 (n := n) (m := m) (K := K)
    (t := Matrix.trace S) (r := realMatrixOperatorNorm S) hn hm hK hS0 hlower hupper
  have hSigma : S = NumStability.HDP.Vector.Covariance.secondMomentMatrix P (fun j ω => X ω j) :=
    meanOuter_eq_secondMomentMatrix P X hAi
  dsimp only
  rw [← hSigma]
  exact ⟨hExpected.1, hExpected.2.trans hRate⟩

end NumStability.HDP.Matrix.CovarianceEstimation
