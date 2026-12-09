import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ComputationalMathematics.Algorithms.CondEstimation
import ComputationalMathematics.Analysis.ConditionEstimatorLowerBound
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Source.ConditionEstimation.PowerMethods.OneNormPowerMethod.Basic
import ComputationalMathematics.Source.ConditionEstimation.OneNorm.LAPACKNormEstimator.Basic
import ComputationalMathematics.Source.ConditionEstimation.OneNorm.LAPACKCounterexample.Basic
import ComputationalMathematics.Source.ConditionEstimation.Foundations.ConditionNumbers.ConditionEstimators

/-!
# Bounds for one-norm condition estimation

The estimated matrix norm is a lower bound, realized by an explicit
matrix–vector norm ratio. Scaling the estimate for an inverse by the norm of
the matrix yields a lower bound on its one-norm condition number.
-/

namespace NumStability

namespace OneNormEstimationAnalysis

open scoped BigOperators

/-- Scaling the LAPACK estimate for `B` by `‖A‖₁` gives a lower bound on
    `‖A‖₁·‖B‖₁`. When `B = A⁻¹`, this product is `κ₁(A)`. -/
theorem scaled_le_kappaOne {n : ℕ} (hn : 0 < n)
    (A B : Fin n → Fin n → ℝ) :
    oneNorm A * lapackNormEstimateGamma hn B ≤ kappaOne A B :=
  condOneNumber_ge_scaled_estimator hn A B

/-- If `A * B = 1`, the scaled LAPACK estimate is at most
    `‖A‖₁·‖A⁻¹‖₁`. -/
theorem condEstimate_le_kappaOne {n : ℕ} (hn : 0 < n)
    (A B : Fin n → Fin n → ℝ)
    (h : (Matrix.of A : Matrix (Fin n) (Fin n) ℝ) *
         (Matrix.of B : Matrix (Fin n) (Fin n) ℝ) = 1) :
    oneNorm A * lapackNormEstimateGamma hn B ≤
      oneNorm A *
        oneNorm (fun i j => (Matrix.of A : Matrix (Fin n) (Fin n) ℝ)⁻¹ i j) :=
  lapack_condEstimate_le_kappaOne hn A B h

/-- The maximum of the power-method estimate and the alternating-vector
    estimate `‖Ab‖₁/‖b‖₁` is at most `‖A‖₁`. -/
theorem lapackNormEstimateLower_bound {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) :
    lapackNormEstimateGamma hn A ≤ oneNorm A :=
  lapackNormEstimator_lower_bound hn A

/-- The returned estimate equals the norm ratio of a matrix–vector product.
    If the power-method estimate attains the maximum,
    `stored_gamma_realized` supplies the normalized iterate
    at which that stored estimate was computed.  If the alternating arm wins,
    take `w = lapackAltVec` directly.  Thus in either branch there are genuine
    vectors `w` and `v = A w` satisfying
    `‖v‖₁ / ‖w‖₁ = γ`, together with `γ ≤ ‖A‖₁`. -/
theorem lapackNormEstimateExact_ratio_witness {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) :
    ∃ (w v : Fin n → ℝ),
      (∀ i, v i = ∑ j : Fin n, A i j * w j) ∧
      oneNormVec v / oneNormVec w = lapackNormEstimateGamma hn A ∧
      lapackNormEstimateGamma hn A ≤ oneNorm A := by
  obtain ⟨wPower, hwPower, hpower⟩ :=
    stored_gamma_realized hn A 5
  let powerEst : ℝ := (oneNormPowerMethod hn A 5).γ
  by_cases h1n : 1 < n
  · let b : Fin n → ℝ := lapackAltVec h1n
    let altEst : ℝ :=
      oneNormVec (fun i => ∑ j : Fin n, A i j * b j) / oneNormVec b
    have hgamma :
        lapackNormEstimateGamma hn A = max powerEst altEst := by
      simp [lapackNormEstimateGamma, lapackNormEstimator, h1n,
        powerEst, altEst, b]
    by_cases hle : powerEst ≤ altEst
    · refine ⟨b, fun i => ∑ j : Fin n, A i j * b j, fun _ => rfl, ?_,
          lapackNormEstimateLower_bound hn A⟩
      rw [hgamma, max_eq_right hle]
    · have halt : altEst ≤ powerEst := (lt_of_not_ge hle).le
      refine ⟨wPower, fun i => ∑ j : Fin n, A i j * wPower j, fun _ => rfl, ?_,
          lapackNormEstimateLower_bound hn A⟩
      rw [hgamma, max_eq_left halt, hwPower, div_one]
      simpa [powerEst] using hpower
  · have hgamma : lapackNormEstimateGamma hn A = powerEst := by
      simp [lapackNormEstimateGamma, lapackNormEstimator, h1n, powerEst]
    refine ⟨wPower, fun i => ∑ j : Fin n, A i j * wPower j, fun _ => rfl, ?_,
        lapackNormEstimateLower_bound hn A⟩
    rw [hgamma, hwPower, div_one]
    simpa [powerEst] using hpower

/-- Compatibility corollary retaining the older `≤ γ` witness surface.  The
    equality is supplied by `lapackNormEstimateExact_ratio_witness`. -/
theorem ratio_witness {n : ℕ} (h1n : 1 < n)
    (A : Fin n → Fin n → ℝ) :
    ∃ (w v : Fin n → ℝ),
      (∀ i, v i = ∑ j : Fin n, A i j * w j) ∧
      oneNormVec v / oneNormVec w ≤ lapackNormEstimateGamma (Nat.lt_of_lt_of_le
        Nat.zero_lt_one (le_of_lt h1n)) A ∧
      lapackNormEstimateGamma (Nat.lt_of_lt_of_le Nat.zero_lt_one
        (le_of_lt h1n)) A ≤ oneNorm A := by
  set hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt h1n) with hhn
  obtain ⟨w, v, hv, hratio, hlower⟩ :=
    lapackNormEstimateExact_ratio_witness hn A
  exact ⟨w, v, hv, hratio.le, hlower⟩

end OneNormEstimationAnalysis
end NumStability
