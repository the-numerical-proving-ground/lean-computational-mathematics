import ComputationalMathematics.Optimization.Modeling.Basic

/-!
# Transportation model target
-/

open scoped BigOperators

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- The transportation minimum is the explicit conjunction of plant
capacity, outlet demand, nonnegativity, and cost comparison conditions. -/
def transportationMinimumFeasibilityEquivalence : Prop :=
  ∀ (Plant Outlet : Type) [Fintype Plant] [Fintype Outlet]
    (cost shipment : Plant → Outlet → ℝ) (capacity : Plant → ℝ) (demand : Outlet → ℝ),
    (shipment ∈ {x : Plant → Outlet → ℝ |
        (∀ i, ∑ j, x i j ≤ capacity i) ∧
        (∀ j, demand j ≤ ∑ i, x i j) ∧
        ∀ i j, 0 ≤ x i j} ∧
      ∀ y ∈ {x : Plant → Outlet → ℝ |
        (∀ i, ∑ j, x i j ≤ capacity i) ∧
        (∀ j, demand j ≤ ∑ i, x i j) ∧
        ∀ i j, 0 ≤ x i j},
        (∑ i, ∑ j, cost i j * shipment i j) ≤
          ∑ i, ∑ j, cost i j * y i j) ↔
    ((∀ i, ∑ j, shipment i j ≤ capacity i) ∧
      (∀ j, demand j ≤ ∑ i, shipment i j) ∧
      (∀ i j, 0 ≤ shipment i j) ∧
      ∀ y : Plant → Outlet → ℝ,
        ((∀ i, ∑ j, y i j ≤ capacity i) ∧
          (∀ j, demand j ≤ ∑ i, y i j) ∧
          ∀ i j, 0 ≤ y i j) →
        (∑ i, ∑ j, cost i j * shipment i j) ≤
          ∑ i, ∑ j, cost i j * y i j)

end ComputationalMathematics.Source.Optimization.Problems
