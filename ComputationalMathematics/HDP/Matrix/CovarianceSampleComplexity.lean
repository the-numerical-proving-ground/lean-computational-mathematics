import ComputationalMathematics.HDP.Matrix.CovarianceEstimation
import Mathlib.Tactic

/-!
# An explicit uniform sample threshold for covariance estimation

The population parameter K stays visible in the sample-size threshold. A single
numerical coefficient works for all dimensions, laws, tolerances and sample
sizes in the stated range, including zero and singular second-moment matrices.
The result is reusable mathematics; source correspondence is recorded separately.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open NumStability
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.CovarianceSampleComplexity
open RankOneSamples

/-- Exact scalar arithmetic for the universal relative-error threshold. -/
lemma rate_le_epsilon {a epsilon m : ℝ} (he : 0 < epsilon) (he1 : epsilon ≤ 1) (hm : 0 < m)
    (h : 147456 * a / epsilon ^ 2 ≤ m) :
    192 * (Real.sqrt (a / m) + a / m) ≤ epsilon := by
  have he2 : 0 < epsilon ^ 2 := sq_pos_of_pos he
  have hprod : 147456 * a ≤ m * epsilon ^ 2 := (div_le_iff₀ he2).mp h
  have hrate : a / m ≤ (epsilon / 384) ^ 2 := by
    apply (div_le_iff₀ hm).2
    nlinarith [hprod]
  have hsqrt : Real.sqrt (a / m) ≤ epsilon / 384 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hrate⟩
  have hsmall : (epsilon / 384) ^ 2 ≤ epsilon / 384 := by
    nlinarith
  have hlinear : a / m ≤ epsilon / 384 := hrate.trans hsmall
  nlinarith

/-- An explicit uniform sample threshold retains the population factor K².
No positive covariance norm or inverse is needed, so zero/singular means remain. -/
theorem expected_iid_secondMoment_error_le_epsilon {n m : ℕ}
    (hn : 2 ≤ n) (hm : 0 < m)
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs) [IsProbabilityMeasure Q]
    (X : Ω → Vec n) (hX : Measurable X) (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P))
    (Xi : Fin m → Ωs → Vec n) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi Q) (hid : ∀ i, IdentDistrib (Xi i) X Q P)
    (epsilon : ℝ) (he : 0 < epsilon) (he1 : epsilon < 1)
    (hsample : 147456 * K ^ 2 * (n : ℝ) * Real.log (n : ℝ) /
      epsilon ^ 2 ≤ (m : ℝ)) :
    let Sigma : Mat n := NumStability.HDP.Vector.Covariance.secondMomentMatrix P (fun j ω => X ω j)
    let error : Ωs → ℝ := fun ω => realMatrixOperatorNorm
      ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (Xi i ω)) - Sigma)
    Integrable error Q ∧ (∫ ω, error ω ∂Q) ≤
      epsilon * realMatrixOperatorNorm Sigma := by
  obtain ⟨hi, hbound⟩ := CovarianceEstimation.expected_iid_secondMoment_error_le_192
    hn hm P Q X hX h2 K hK hb Xi hXi hind hid
  have hstep := rate_le_epsilon he he1.le (Nat.cast_pos.mpr hm)
    (show 147456 * (K ^ 2 * (n : ℝ) * Real.log (n : ℝ)) / epsilon ^ 2 ≤ (m : ℝ) by
      convert hsample using 1; ring)
  refine ⟨hi, hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hstep (norm_nonneg (realMatrixContinuousLinearMap _))

end NumStability.HDP.Matrix.CovarianceSampleComplexity
