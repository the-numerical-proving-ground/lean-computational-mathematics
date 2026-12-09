import ComputationalMathematics.Source.Probability.Inequalities.AsymptoticNotation.Signature

/-! contract for the asymptotic-notation footnote. -/

noncomputable section

open Filter

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.AsymptoticComparisons

/-- footnote 1: two-sided and one-sided comparison up to
positive constant factors, either everywhere or eventually at infinity. -/
theorem asymptotic_comparison_conventions :
    ∀ f g : ℕ → ℝ,
      (IsComparableEverywhere f g ↔
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ n, c * f n ≤ g n ∧ g n ≤ C * f n) ∧
      (IsComparableEventually f g ↔
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ n in Filter.atTop, c * f n ≤ g n ∧ g n ≤ C * f n) ∧
      (IsLessSimEverywhere f g ↔
        ∃ C : ℝ, 0 < C ∧ ∀ n, f n ≤ C * g n) ∧
      (IsLessSimEventually f g ↔
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in Filter.atTop, f n ≤ C * g n) ∧
      (IsGreaterSimEverywhere f g ↔
        ∃ c : ℝ, 0 < c ∧ ∀ n, g n ≤ c * f n) ∧
      (IsGreaterSimEventually f g ↔
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, g n ≤ c * f n) := by
  intro f g
  simp [IsComparableEverywhere, IsComparableEventually,
    IsLessSimEverywhere, IsLessSimEventually, IsGreaterSimEverywhere,
    IsGreaterSimEventually]

/-- The implementation inhabits the frozen source-facing signature. -/
theorem asymptotic_contract :
    asymptotic_contract_type :=
  asymptotic_comparison_conventions

end NumStability.HDP.Contract
