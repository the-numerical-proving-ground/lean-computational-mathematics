import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Cauchy
import ComputationalMathematics.HDP.Scalar.Preliminaries.Basic

/-! Frozen proof-free signature for the corrected public form of.
    The public contract exports the valid positive/negative-part identities,
    the signed formula under integrability, and the two standard-Cauchy tail
    divergences that certify the source-level `∞ - ∞` obstruction. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

def signed_layer_cake_contract_type : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X),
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
    )

end NumStability.HDP.Contract
