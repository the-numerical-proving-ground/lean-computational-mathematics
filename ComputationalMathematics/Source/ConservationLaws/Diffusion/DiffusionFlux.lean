/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.FickFluxModel

/-!
# Centered diffusion flux

An interface indexed by `i` lies between cells `i - 1` and `i`. The supplied
interface coefficient represents the source's chosen approximation to the
physical diffusivity there; its accuracy is a separate question.
-/

namespace NumStability

/-- The proposed two-cell diffusion flux uses the Fick law with a
centered difference quotient as its discrete gradient. -/
noncomputable def diffusionInterfaceFlux
    (interfaceDiffusivity cellAverage : ℤ → ℝ) (cellWidth : ℝ) (i : ℤ) : ℝ :=
  ConservationLaws.fickFlux (interfaceDiffusivity i)
    ((cellAverage i - cellAverage (i - 1)) / cellWidth)

/-- The scheme class specified by the relation on a uniform positive-width grid. -/
def IsDiffusionFlux
    (interfaceDiffusivity cellAverage : ℤ → ℝ) (cellWidth : ℝ)
    (interfaceFlux : ℤ → ℝ) : Prop :=
  0 < cellWidth ∧ ∀ i,
    interfaceFlux i =
      -(interfaceDiffusivity i *
        ((cellAverage i - cellAverage (i - 1)) / cellWidth))

/-- The discrete Fick-flux construction realizes exactly the displayed
interface formula. -/
theorem diffusionFlux
    (interfaceDiffusivity cellAverage : ℤ → ℝ) (cellWidth : ℝ)
    (hwidth : 0 < cellWidth) :
    IsDiffusionFlux interfaceDiffusivity cellAverage cellWidth
      (fun i => diffusionInterfaceFlux
        interfaceDiffusivity cellAverage cellWidth i) := by
  refine ⟨hwidth, ?_⟩
  intro i
  rfl

end NumStability
