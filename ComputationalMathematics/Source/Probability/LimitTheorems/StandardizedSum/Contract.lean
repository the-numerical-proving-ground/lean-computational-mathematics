import ComputationalMathematics.HDP.Scalar.LimitTheorems
import ComputationalMathematics.HDP.Scalar.Preliminaries

/-!
# Contract: HDP normalized CLT sum

This leaf records the normalized sum displayed in the theorem
and the algebraic equivalence of its two forms under explicit positive-variance
and moment identities.
-/

namespace NumStability.HDP.Contract

open MeasureTheory
open scoped BigOperators

/--
The second displayed formula for the normalized sum in the theorem:
`Z_N = (σ * √N)⁻¹ ∑_{i < N} (X_i - m)`.
-/
noncomputable def centered_normalized_partial_sum
    {Ω : Type*} (X : ℕ → Ω → ℝ) (m σ : ℝ) (N : ℕ) : Ω → ℝ :=
  fun ω => (σ * Real.sqrt (N : ℝ))⁻¹ *
    ∑ i ∈ Finset.range N, (X i ω - m)

/-- Measurability of the normalized sum, used by its distributional wrapper. -/
theorem zn_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (m σ : ℝ) (N : ℕ)
    (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (centered_normalized_partial_sum X m σ N) μ := by
  unfold centered_normalized_partial_sum
  apply AEMeasurable.const_mul
  exact (Finset.range N).aemeasurable_fun_sum fun i _ ↦
    (hX i).sub aemeasurable_const

/--
The two displayed formulas for `Z_N` agree when the partial sum has mean
`N m`, variance `N σ²`, and `N, σ` are positive.
-/
theorem zn_eq_source_normalization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (m σ : ℝ) (N : ℕ)
    (hN : 0 < N) (hσ : 0 < σ)
    (hMean :
      NumStability.HDP.Scalar.Preliminaries.expectation μ
          (fun ω => ∑ i ∈ Finset.range N, X i ω) =
        (N : ℝ) * m)
    (hVar :
      NumStability.HDP.Scalar.Preliminaries.variance μ
          (fun ω => ∑ i ∈ Finset.range N, X i ω) =
        (N : ℝ) * σ ^ 2) :
    (fun ω =>
      ((∑ i ∈ Finset.range N, X i ω) -
          NumStability.HDP.Scalar.Preliminaries.expectation μ
            (fun ω => ∑ i ∈ Finset.range N, X i ω)) /
        Real.sqrt
          (NumStability.HDP.Scalar.Preliminaries.variance μ
            (fun ω => ∑ i ∈ Finset.range N, X i ω))) =
      centered_normalized_partial_sum X m σ N := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrt :
      Real.sqrt ((N : ℝ) * σ ^ 2) =
        σ * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul hNreal.le, Real.sqrt_sq_eq_abs, abs_of_pos hσ, mul_comm]
  funext ω
  rw [hMean, hVar, hsqrt, div_eq_inv_mul]
  congr 1
  rw [Finset.sum_sub_distrib]
  simp [nsmul_eq_mul]

end NumStability.HDP.Contract
