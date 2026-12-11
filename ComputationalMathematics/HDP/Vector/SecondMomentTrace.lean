import ComputationalMathematics.HDP.Vector.Covariance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Trace of an uncentered second-moment matrix

Square-integrable coordinates make the squared Euclidean norm integrable.
Commuting the finite diagonal sum with expectation identifies its integral
with the trace of the uncentered second-moment matrix. Every finite dimension
and arbitrary measures are allowed; the Euclidean vector is explicit.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace NumStability.HDP.Vector.SecondMomentTrace

/-- Square-integrable coordinates have an integrable sum of squares. -/
theorem integrable_sum_squares {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} (X : Fin n → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) :
    Integrable (fun ω => ∑ i, (X i ω) ^ 2) μ := by
  apply integrable_finsetSum
  intro i _
  simpa only [pow_two] using! (hX i).integrable_mul (hX i)

/-- The trace of the second-moment matrix is the integral of the coordinate sum of squares. -/
theorem trace_secondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} (X : Fin n → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) :
    Matrix.trace (Covariance.secondMomentMatrix μ X) = ∫ ω, ∑ i, (X i ω) ^ 2 ∂μ := by
  simp only [Matrix.trace, Matrix.diag, Covariance.secondMomentMatrix]
  rw [integral_finsetSum]
  · simp only [pow_two]
  · intro i _
    simpa only [pow_two] using! (hX i).integrable_mul (hX i)

/-- The explicit Euclidean vector has squared norm equal to the sum of coordinate squares. -/
theorem squared_norm_eq_sum {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    ‖(WithLp.toLp 2 (fun i => X i ω) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ∑ i, (X i ω) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- The squared Euclidean norm is integrable and its integral equals the second-moment trace. -/
theorem trace_eq_integral_squared_norm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} (X : Fin n → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) :
    Integrable (fun ω => ‖(WithLp.toLp 2 (fun i => X i ω) : EuclideanSpace ℝ (Fin n))‖ ^ 2) μ ∧
      Matrix.trace (Covariance.secondMomentMatrix μ X) =
        ∫ ω, ‖(WithLp.toLp 2 (fun i => X i ω) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂μ := by
  simp only [squared_norm_eq_sum]
  exact ⟨integrable_sum_squares X hX, trace_secondMomentMatrix X hX⟩

end NumStability.HDP.Vector.SecondMomentTrace
