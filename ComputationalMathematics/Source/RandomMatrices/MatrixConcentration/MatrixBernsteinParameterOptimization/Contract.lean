import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterOptimization.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterEntrywiseExpectation.Contract

/-!
# Proof of the matrix Bernstein parameter optimization

For a finite measure, an inequality or equality between the measure of an event and a
nonnegative real number (through `ENNReal.ofReal`) holds exactly when it holds for the
real-valued measure `μ.real`. Rewriting with these equivalences reduces the statement to its
real-valued formulation, which is already proved.
-/

noncomputable section
universe u
open MeasureTheory

namespace NumStability.HDP.Contract.MatrixBernsteinParameterOptimization

private theorem measure_le_real_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω) (b : ℝ) (hb : 0 ≤ b) :
    μ A ≤ ENNReal.ofReal b ↔ μ.real A ≤ b := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top μ A) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hb]
  rfl

private theorem measure_le_sum_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B C : Set Ω) :
    μ A ≤ μ B + μ C ↔ μ.real A ≤ μ.real B + μ.real C := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top μ A)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B, measure_ne_top μ C⟩),
    ENNReal.toReal_add (measure_ne_top μ B) (measure_ne_top μ C)]
  rfl

private theorem measure_eq_one_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Set Ω) : μ A = 1 ↔ μ.real A = 1 :=
  (ENNReal.toReal_eq_one_iff _).symm

private theorem measure_le_one_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω) : μ A ≤ 1 ↔ μ.real A ≤ 1 := by
  simpa using measure_le_real_iff μ A 1 (by positivity)

private theorem measure_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω) : μ A = 0 ↔ μ.real A = 0 := by
  change μ A = 0 ↔ (μ A).toReal = 0
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ A)]

theorem statement_iff_alternative :
    Statement.{u} ↔ MatrixBernsteinParameterEntrywiseExpectation.Statement.{u} := by
  unfold Statement MatrixBernsteinParameterEntrywiseExpectation.Statement
  refine forall_congr' (fun n => forall_congr' (fun N => imp_congr_right (fun hn => ?_)))
  dsimp only
  refine forall_congr' (fun Ω => forall_congr' (fun hspace => forall_congr' (fun μ =>
    forall_congr' (fun hprob => ?_))))
  let : MeasurableSpace Ω := hspace
  let : IsProbabilityMeasure μ := hprob
  simp (disch := positivity) only [measure_le_real_iff, measure_le_sum_iff, measure_le_one_iff,
    measure_eq_one_iff, measure_eq_zero_iff]

theorem contract : Statement.{u} :=
  statement_iff_alternative.mpr MatrixBernsteinParameterEntrywiseExpectation.contract


end NumStability.HDP.Contract.MatrixBernsteinParameterOptimization
