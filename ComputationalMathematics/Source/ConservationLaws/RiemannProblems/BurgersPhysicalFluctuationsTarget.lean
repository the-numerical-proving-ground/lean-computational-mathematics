/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.GodunovBurgersFlux

/-!
# Actual Burgers physical fluctuations and the scalar entropy correction

The concrete-model reading of the equations,, and the relation uses the
physical, the qualified wave representation, and the
transonic replacement. A continuous rarefaction is not a single jump.
The separately defined fan/shock contributions give a derived representation
of the same physical fluctuations, with no split identity assumed.
-/

namespace NumStability

/-- The physical flux of the actual selected positive-time zero-ray state. -/
noncomputable def burgersPhysicalInterfaceFlux (left right : ℝ) : ℝ :=
  (burgersSelectedInterfaceState left right) ^ 2 / 2

/-- The physical negative fluctuation as defined in source. -/
noncomputable def burgersPhysicalMinusFluctuation (left right : ℝ) : ℝ :=
  burgersPhysicalInterfaceFlux left right - left ^ 2 / 2

/-- The physical positive fluctuation as defined in source. -/
noncomputable def burgersPhysicalPlusFluctuation (left right : ℝ) : ℝ :=
  right ^ 2 / 2 - burgersPhysicalInterfaceFlux left right

/-- Independently computed negative net effect of the selected fan or shock.
The fan integral is a derived representation, not a literal finite jump sum. -/
noncomputable def burgersFanShockMinusContribution (left right : ℝ) : ℝ :=
  if left ≤ right then ∫ speed in left..right, min 0 speed
  else min 0 ((left + right) / 2) * (right - left)

/-- Independently computed positive net effect of the selected fan or shock. -/
noncomputable def burgersFanShockPlusContribution (left right : ℝ) : ℝ :=
  if left ≤ right then ∫ speed in left..right, max 0 speed
  else max 0 ((left + right) / 2) * (right - left)

/-- The physical per-cell fluctuation update. The positive fluctuation comes
from the left interface and the negative one from the right interface. -/
noncomputable def burgersPhysicalFluctuationUpdate
    (timeStep cellWidth left center right : ℝ) : ℝ :=
  center - (timeStep / cellWidth) *
    (burgersPhysicalPlusFluctuation left center +
      burgersPhysicalMinusFluctuation center right)

/-- The complete all-state pair correspondence, physical time average,
entropy-corrected wave representation and conservative per-cell update.
Exact assembled-grid REA identification retains its separate CFL hypotheses. -/
def BurgersPhysicalFluctuationsSpecification : Prop :=
  (∀ left right : ℝ,
    (∀ time : ℝ, 0 < time →
      burgersSelectedField left right 0 time =
        burgersSelectedInterfaceState left right) ∧
    (∀ duration : ℝ, 0 < duration →
      (∫ time in (0 : ℝ)..duration,
        (burgersSelectedField left right 0 time) ^ 2 / 2) / duration =
          burgersPhysicalInterfaceFlux left right) ∧
    burgersPhysicalInterfaceFlux left right =
      max ((max 0 left) ^ 2 / 2) ((min 0 right) ^ 2 / 2) ∧
    burgersFanShockMinusContribution left right =
      burgersPhysicalMinusFluctuation left right ∧
    burgersFanShockPlusContribution left right =
      burgersPhysicalPlusFluctuation left right ∧
    (burgersPhysicalMinusFluctuation left right,
      burgersPhysicalPlusFluctuation left right) =
      (if left < 0 ∧ 0 < right then (-(left ^ 2) / 2, right ^ 2 / 2)
       else (min 0 ((left + right) / 2) * (right - left),
         max 0 ((left + right) / 2) * (right - left))) ∧
    burgersPhysicalInterfaceFlux left right =
      left ^ 2 / 2 + burgersPhysicalMinusFluctuation left right ∧
    burgersPhysicalInterfaceFlux left right =
      right ^ 2 / 2 - burgersPhysicalPlusFluctuation left right ∧
    burgersPhysicalMinusFluctuation left right +
      burgersPhysicalPlusFluctuation left right = right ^ 2 / 2 - left ^ 2 / 2 ∧
    (right < left → left + right = 0 → ∀ representative : ℝ,
      representative = left ∨ representative = right →
        representative ^ 2 / 2 = burgersPhysicalInterfaceFlux left right ∧
        burgersPhysicalMinusFluctuation left right = 0 ∧
        burgersPhysicalPlusFluctuation left right = 0)) ∧
  ∀ left center right timeStep cellWidth : ℝ,
    0 < timeStep → 0 < cellWidth →
      burgersPhysicalFluctuationUpdate timeStep cellWidth left center right =
        center - (timeStep / cellWidth) *
          (burgersPhysicalInterfaceFlux center right -
            burgersPhysicalInterfaceFlux left center)

end NumStability
