/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.RichtmyerPredictor
import ComputationalMathematics.Source.ConservationLaws.Diffusion.DiffusionFlux
import ComputationalMathematics.Source.ConservationLaws.TimeStepping.PositiveSpeedUpwind

/-!
# A specified scalar artificial-viscosity correction

The uncorrected flux is the actual Richtmyer flux on a scalar linear physical
flux, represented in its sole `Fin 1` component. The correction is the actual
Fick flux on the centered two-cell gradient. Its coefficient is chosen to cancel
the scalar antidiffusive correction of the relation. The update is the existing
conservative flux-difference construction; no inverse or nonoscillation property
is assumed by these definitions.
-/

namespace NumStability

/-- The actual scalar linear Richtmyer/Lax--Wendroff face flux. -/
noncomputable def scalarLWFaceFlux
    (speed timeStep cellWidth left right : ℝ) : ℝ :=
  richtmyerFlux timeStep cellWidth
    (fun (state : Fin 1 → ℝ) (_ : Fin 1) => speed * state 0)
    (fun _ : Fin 1 => left) (fun _ : Fin 1 => right) 0

/-- The diffusion coefficient of the proposed exact scalar cancellation. -/
noncomputable def scalarLWAddedViscosity
    (speed timeStep cellWidth : ℝ) : ℝ :=
  speed * cellWidth / 2 * (1 - speed * timeStep / cellWidth)

/-- The actual Fick correction on the centered two-state gradient. -/
noncomputable def scalarLWAddedDiffusiveFlux
    (speed timeStep cellWidth left right : ℝ) : ℝ :=
  ConservationLaws.fickFlux
    (scalarLWAddedViscosity speed timeStep cellWidth)
    ((right - left) / cellWidth)

/-- The actual Richtmyer face flux plus the specified artificial viscosity. -/
noncomputable def scalarLWCorrectedFaceFlux
    (speed timeStep cellWidth left right : ℝ) : ℝ :=
  scalarLWFaceFlux speed timeStep cellWidth left right +
    scalarLWAddedDiffusiveFlux speed timeStep cellWidth left right

/-- The corrected numerical flux at the left interface of cell `i`. -/
noncomputable def scalarLWCorrectedInterfaceFlux
    (speed timeStep cellWidth : ℝ) (old : ℤ → ℝ) (i : ℤ) : ℝ :=
  scalarLWCorrectedFaceFlux speed timeStep cellWidth
    (old (i - 1)) (old i)

/-- One actual conservative step using the specified corrected interface flux. -/
noncomputable def scalarLWCorrectedStep
    (speed timeStep cellWidth : ℝ) (old : ℤ → ℝ) (i : ℤ) : ℝ :=
  conservativeFluxDifferenceUpdateInt (timeStep / cellWidth) old
    (scalarLWCorrectedInterfaceFlux speed timeStep cellWidth old) i

end NumStability
