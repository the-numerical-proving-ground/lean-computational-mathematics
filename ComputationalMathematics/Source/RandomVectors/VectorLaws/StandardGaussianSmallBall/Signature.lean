import ComputationalMathematics.HDP.Vector.GaussianNormConcentration

/-! Frozen proof-free signature for. -/

noncomputable section

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def standard_gaussian_small_ball_contract_type : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 0 < n →
    (NumStability.standardGaussianVectorMeasure n).real
        {x | NumStability.vecNorm2 x < Real.sqrt n / 2} ≤
      2 * Real.exp (-(c * n))


end NumStability.HDP.Contract
