import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLaplaceTransformOperatorNorm.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.Laplace

/-!
# Proof of the Laplace transform bound

For bounded measurable symmetric matrices the largest eigenvalue `Y` of the sum is almost
everywhere measurable and `exp(θ Y)` is integrable (`finite_sum_largest_exponential_inputs`).
Since `x ↦ exp(θ x)` is nondecreasing for `θ ≥ 0`, `{Y ≥ t} ⊆ {exp(θ t) ≤ exp(θ Y)}`, and
Markov's inequality for the nonnegative function `exp(θ Y)` bounds the measure of the larger
event. For `θ > 0` the map is strictly increasing and the two events coincide.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.MatrixLaplaceTransformOperatorNorm
open NumStability.HDP.Matrix.RealSpectral
/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩

theorem contract : matrixLaplaceTransformStatement.{u} := by
  intro n N hn
  dsimp only
  intro Ω _ μ _ X K hm hsym _ hb _
  have hy := (finite_sum_largest_exponential_inputs hn μ X hm hsym hb
    (theta := 0) (by norm_num)).1
  refine ⟨hy, ?_⟩
  intro t _ θ hθ
  obtain ⟨_, hA, hi⟩ := finite_sum_largest_exponential_inputs hn μ X hm hsym hb hθ
  have hB : NullMeasurableSet
      {o | Real.exp (θ*t) ≤ Real.exp (θ * largestEigenvalue (∑ i, X i o))} μ :=
    nullMeasurableSet_le aemeasurable_const ((hy.const_mul θ).exp)
  have hsub : {o | t ≤ largestEigenvalue (∑ i, X i o)} ⊆
      {o | Real.exp (θ*t) ≤ Real.exp (θ * largestEigenvalue (∑ i, X i o))} := by
    intro o ho
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ho hθ)
  have hAB : μ.real {o | t ≤ largestEigenvalue (∑ i, X i o)} ≤
      μ.real {o | Real.exp (θ*t) ≤ Real.exp (θ * largestEigenvalue (∑ i, X i o))} :=
    measureReal_mono hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun o => (Real.exp_pos (θ * largestEigenvalue (∑ i, X i o))).le))
    hi (Real.exp (θ*t))
  have hdiv : μ.real {o | Real.exp (θ*t) ≤ Real.exp (θ * largestEigenvalue (∑ i, X i o))} ≤
      (∫ o, Real.exp (θ * largestEigenvalue (∑ i, X i o)) ∂μ) / Real.exp (θ*t) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
  have hBound : μ.real {o | Real.exp (θ*t) ≤ Real.exp (θ * largestEigenvalue (∑ i, X i o))} ≤
      Real.exp (-θ*t) * ∫ o, Real.exp (θ * largestEigenvalue (∑ i, X i o)) ∂μ := by
    calc
      _ ≤ (∫ o, Real.exp (θ * largestEigenvalue (∑ i, X i o)) ∂μ) / Real.exp (θ*t) := hdiv
      _ = _ := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        simp only [neg_mul]
        ring
  refine ⟨hA t, hB, hi, hAB, hBound, hAB.trans hBound, ?_⟩
  intro hθpos
  have heq : {o | t ≤ largestEigenvalue (∑ i, X i o)} =
      {o | Real.exp (θ*t) ≤ Real.exp (θ * largestEigenvalue (∑ i, X i o))} := by
    ext o
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ hθpos]
  exact ⟨heq, congrArg μ.real heq⟩

end NumStability.HDP.Contract.MatrixLaplaceTransformOperatorNorm
