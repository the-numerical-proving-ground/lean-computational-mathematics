import ComputationalMathematics.HDP.Tensor.AnalyticFeature

/-! Frozen proof-free signature for. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def analytic_feature_kernel_contract_type : Prop :=
  ∀ (n : ℕ) (f : ℝ → ℝ) (a : ℕ → ℝ)
      (ha : ∀ k, 0 ≤ a k)
      (hseries : NumStability.HDP.Tensor.GloballyConvergentPowerSeries f a)
      (u v : Fin n → ℝ),
    ⟪NumStability.HDP.Tensor.powerSeriesFeature f a ha hseries u,
      NumStability.HDP.Tensor.powerSeriesFeature f a ha hseries v⟫_ℝ =
      f (∑ i, u i * v i)


end NumStability.HDP.Contract
