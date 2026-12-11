import ComputationalMathematics.HDP.Vector.SecondMomentTrace
import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.TraceSecondMoment.Signature

/-!
# Trace of the second-moment matrix: proof

Measurable coordinates with integrable squares belong to `L²`. This gives integrability of all
products `Xᵢ Xⱼ` and of `‖X‖²`, and the finite identity between the trace and the sum of the
coordinate second moments gives `E ‖X‖² = tr E[X Xᵀ]`, in every finite dimension and on every
probability space.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract
open MeasureTheory

/-- `E ‖X‖² = tr E[X Xᵀ]` for real coordinates with finite second moments. -/
theorem trace_second_moment : traceSecondMomentStatement.{u} := by
  intro n Ω _ μ _ X hm hs
  have hX : ∀ i, MemLp (X i) 2 μ := fun i =>
    (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr (hs i)
  obtain ⟨hi, he⟩ :=
    NumStability.HDP.Vector.SecondMomentTrace.trace_eq_integral_squared_norm X hX
  exact ⟨fun i j => (hX i).integrable_mul (hX j), hi, he.symm⟩

end NumStability.HDP.Contract
