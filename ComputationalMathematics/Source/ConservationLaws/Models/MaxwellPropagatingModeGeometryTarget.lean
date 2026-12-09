/-
SPDX-License-Identifier: MIT
-/

/-

The printed discussion concerns one propagating electromagnetic plane wave.
This target allows both transverse polarizations and any spatial direction.
The nonzero eigenvalue excludes stationary longitudinal modes.
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.MaxwellDirectionalHyperbolicityTarget
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# MaxwellPropagatingModeGeometryTarget

Target for the geometry of propagating Maxwell modes.
-/

namespace NumStability.ConservationLaws

/-- Every nonstationary eigenmode of the full six-state directional Maxwell
symbol has electric and magnetic vectors transverse to its propagation
direction and orthogonal to each other. -/
def maxwellPropagatingModeGeometryTarget : Prop :=
  ∀ (permittivity permeability : ℝ) (direction : MaxwellVector)
    (speed : ℝ) (state : MaxwellStateIndex → ℝ),
    0 < permittivity → 0 < permeability → speed ≠ 0 →
    Module.End.HasEigenvector
      (Matrix.toLin' (maxwellDirectionalMatrix permittivity permeability direction))
      speed state →
    let electric : MaxwellVector := state ∘ Sum.inl
    let magnetic : MaxwellVector := state ∘ Sum.inr
    dotProduct direction electric = 0 ∧
      dotProduct direction magnetic = 0 ∧
      dotProduct electric magnetic = 0


end NumStability.ConservationLaws
