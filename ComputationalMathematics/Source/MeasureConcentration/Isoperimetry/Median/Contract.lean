import ComputationalMathematics.Source.MeasureConcentration.Isoperimetry.Median.Signature
import ComputationalMathematics.HDP.Scalar.Median

/-!
# Proof of the characterization and existence of medians

The characterization of `IsMedian` holds by definition, and existence follows from
the general existence of medians of measurable real random variables.
-/
noncomputable section
namespace NumStability.HDP.Contract.Median

/-- Medians are characterized by the two closed half-probability inequalities, and
every measurable real random variable has a median. -/
theorem median_characterization_and_existence : medianCharacterizationAndExistenceStatement := by
  intro Ω _ P _ Y hY
  refine ⟨fun _ => Iff.rfl, ?_⟩
  exact NumStability.HDP.Scalar.exists_median_of_measurable P hY

end NumStability.HDP.Contract.Median
