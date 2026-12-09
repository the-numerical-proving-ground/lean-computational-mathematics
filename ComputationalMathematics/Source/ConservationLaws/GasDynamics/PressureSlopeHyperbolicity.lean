/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Analysis.Calculus.Deriv.Mul
import ComputationalMathematics.Source.ConservationLaws.GasDynamics.PressureSlopeHyperbolicityTarget
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.PSystemHyperbolicity

/-!
# Generic p-system hyperbolicity

The existing p-system eigenbasis proof uses only the local negative slope in
its matrix calculation. An affine pressure law at positive volume transfers
that result to the same generic matrix at any real state.
-/

namespace NumStability.ConservationLaws

/-- The generic p-system is hyperbolic wherever its actual pressure slope is
negative, including signed states outside the physical gas domain. -/
theorem pressureSlopeHyperbolicity : pressureSlopeHyperbolicityTarget := by
  intro pressureLaw specificVolume pressureSlope _ hslope
  have hderiv :
      HasDerivAt (fun z : ℝ => pressureSlope * z) pressureSlope 1 := by
    simpa using (hasDerivAt_id (x := (1 : ℝ))).const_mul pressureSlope
  exact pSystemHyperbolicity
    (fun z : ℝ => pressureSlope * z) 1 pressureSlope
    (by norm_num) hderiv hslope

end NumStability.ConservationLaws
