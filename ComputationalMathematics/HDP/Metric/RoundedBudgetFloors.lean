import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Actual rounded anchor and data budgets

The budgets are natural floors, rather than supplied integers satisfying
rounding estimates. Under the explicit size hypotheses, each floor retains
half its real-valued budget. The two actual integer budgets and the origin
fit within N points. No logarithmic endpoint estimate, counting gap or JL
lower bound is asserted here.
-/

noncomputable section
set_option autoImplicit false

namespace NumStability.HDP.Metric.RoundedBudgetFloors

/-- The actual anchor budget for the numerical parameter A. -/
def delta (N : ℕ) (A : ℝ) : ℕ := Nat.floor ((N : ℝ) / (4 * A))

/-- The actual number of ordered sparse data labels. -/
def q (N : ℕ) : ℕ := Nat.floor ((N : ℝ) / 2)

/-- The anchor floor is positive and retains half the real anchor budget. -/
theorem delta_bounds (N : ℕ) (A : ℝ) (hA : 1 ≤ A)
    (hsize : 2 ≤ (N : ℝ) / (4 * A)) :
    1 ≤ delta N A ∧ (N : ℝ) / (8 * A) ≤ (delta N A : ℝ) ∧
      (delta N A : ℝ) ≤ (N : ℝ) / (4 * A) := by
  have hApos : 0 < A := by linarith only [hA]
  have hupper : (delta N A : ℝ) ≤ (N : ℝ) / (4 * A) :=
    Nat.floor_le (by positivity)
  have hnext : (N : ℝ) / (4 * A) < (delta N A : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hhalf : ((N : ℝ) / (4 * A)) / 2 ≤ (delta N A : ℝ) := by
    linarith only [hsize, hnext]
  have hpositive : 1 ≤ delta N A := by
    have hreal : (1 : ℝ) ≤ (delta N A : ℝ) := by
      linarith only [hsize, hhalf]
    exact_mod_cast hreal
  refine ⟨hpositive, ?_, hupper⟩
  have hden : 4 * A * 2 = 8 * A := by ring
  simpa only [div_div, hden] using hhalf

/-- The data floor is positive and retains half the real data budget. -/
theorem q_bounds (N : ℕ) (hN : 4 ≤ N) :
    1 ≤ q N ∧ (N : ℝ) / 4 ≤ (q N : ℝ) ∧
      (q N : ℝ) ≤ (N : ℝ) / 2 := by
  have hNreal : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hupper : (q N : ℝ) ≤ (N : ℝ) / 2 :=
    Nat.floor_le (by positivity)
  have hnext : (N : ℝ) / 2 < (q N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlower : (N : ℝ) / 4 ≤ (q N : ℝ) := by
    linarith only [hNreal, hnext]
  have hpositive : 1 ≤ q N := by
    have hreal : (1 : ℝ) ≤ (q N : ℝ) := by
      linarith only [hNreal, hlower]
    exact_mod_cast hreal
  exact ⟨hpositive, hlower, hupper⟩

/-- The origin, anchors and ordered data labels fit in the actual point budget.
This upper budget needs no lower bound on the unrounded anchor count. -/
theorem total_budget_le (N : ℕ) (A : ℝ) (hA : 1 ≤ A) (hN : 4 ≤ N) :
    1 + delta N A + q N ≤ N := by
  have hApos : 0 < A := by linarith only [hA]
  have hdelta : (delta N A : ℝ) ≤ (N : ℝ) / (4 * A) :=
    Nat.floor_le (by positivity)
  have hquarter : (N : ℝ) / (4 * A) ≤ (N : ℝ) / 4 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num)
      (by linarith only [hA])
  have hq : (q N : ℝ) ≤ (N : ℝ) / 2 := (q_bounds N hN).2.2
  have hNreal : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hreal : (1 : ℝ) + (delta N A : ℝ) + (q N : ℝ) ≤ (N : ℝ) := by
    linarith only [hdelta, hquarter, hq, hNreal]
  exact_mod_cast hreal

end NumStability.HDP.Metric.RoundedBudgetFloors
