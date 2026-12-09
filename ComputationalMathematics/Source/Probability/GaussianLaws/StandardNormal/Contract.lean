import ComputationalMathematics.HDP.Scalar.LimitTheorems

/-!
Standard Normal specification interface.

The semantic producer owns the canonical Gaussian law and the random-variable
predicate; this leaf owns only the stable source-facing law name.
-/

namespace NumStability.HDP.Contract

open MeasureTheory

/-- The standard normal probability law,. -/
noncomputable def real_standard_gaussian_measure : Measure ℝ :=
  NumStability.HDP.Scalar.LimitTheorems.standardNormalLaw

/-- The standard normal law bundled as a probability measure for weak/CDF limits. -/
noncomputable def standard_normal_probability :
    ProbabilityMeasure ℝ :=
  ⟨real_standard_gaussian_measure, by
    dsimp [real_standard_gaussian_measure]
    infer_instance⟩

/-- the density of the standard normal law. -/
theorem standard_normal :
    real_standard_gaussian_measure =
        volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) ∧
      ProbabilityTheory.gaussianPDFReal 0 1 =
        fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  constructor
  · simpa [real_standard_gaussian_measure,
      NumStability.HDP.Scalar.LimitTheorems.standardNormalLaw] using
      (ProbabilityTheory.gaussianReal_of_var_ne_zero 0
        (v := (1 : NNReal)) one_ne_zero)
  · exact NumStability.HDP.Scalar.LimitTheorems.standardNormalLaw_pdf

end NumStability.HDP.Contract
