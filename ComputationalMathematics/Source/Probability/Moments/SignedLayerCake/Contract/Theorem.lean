import Mathlib.Probability.Distributions.Cauchy
import ComputationalMathematics.HDP.Scalar.Preliminaries.Basic

/-! Stable forwarding module for the corrected form of
-/

noncomputable section

namespace NumStability.HDP.Contract

open MeasureTheory

/-!
standard-Cauchy obstruction in. -/
theorem signed_layer_cake
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) :
    (
      (((∫⁻ ω, ENNReal.ofReal (max (X ω) 0) ∂μ =
        ∫⁻ t in Set.Ioi 0, μ {ω | t < max (X ω) 0}) ∧
      (∫⁻ ω, ENNReal.ofReal (max (-X ω) 0) ∂μ =
        ∫⁻ t in Set.Ioi 0, μ {ω | t < max (-X ω) 0})) ∧
      (∀ hInt : Integrable X μ,
        (∫ ω, X ω ∂μ) =
          (∫ t in Set.Ioi 0, μ.real {a | t < X a}) -
            (∫ t in Set.Iio 0, μ.real {a | X a < t})))
      ∧
        ((∫⁻ t in Set.Ioi 0,
          ProbabilityTheory.cauchyMeasure 0 1 {x | t < x}) = ⊤) ∧
        ((∫⁻ t in Set.Iio 0,
          ProbabilityTheory.cauchyMeasure 0 1 {x | x < t}) = ⊤)
    ) := by
  exact NumStability.HDP.Scalar.Preliminaries.signedLayerCakeCorrectedWithCauchy hX

end NumStability.HDP.Contract
