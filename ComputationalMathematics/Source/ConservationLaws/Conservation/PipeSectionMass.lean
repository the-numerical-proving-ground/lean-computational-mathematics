/-
SPDX-License-Identifier: MIT
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Pipe Section Mass



spatial integral of the tracer density at a fixed time. The density is measured
as mass per unit length, after multiplication by cross-sectional area when
starting from volumetric density.

This module records that definition. It does not assert conservation in time
or characterize physical mass through abstract properties of an integral.

The definition uses Mathlib's oriented interval integral. Its physical reading
uses ordered endpoints and an integrable, nonnegative density. Reversed
endpoints give a signed quantity; Mathlib's totalized value on a nonintegrable
density is not a physical mass. The identity below only unfolds the definition.
-/

namespace NumStability

/-- The oriented spatial integral in, at a fixed time. -/
noncomputable def sectionMass
    (q : ℝ → ℝ → ℝ) (x₁ x₂ t : ℝ) : ℝ :=
  ∫ x in x₁..x₂, q x t

/-- The defining formula; this is a notation correspondence. -/
theorem eq_intervalIntegral
    (q : ℝ → ℝ → ℝ) (x₁ x₂ t : ℝ) :
    sectionMass q x₁ x₂ t = ∫ x in x₁..x₂, q x t := rfl

end NumStability
