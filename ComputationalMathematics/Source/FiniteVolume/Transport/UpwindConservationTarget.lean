/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.FiniteVolume.PlanarUpwindFlux
import ComputationalMathematics.Source.FiniteVolume.Mesh.CellUnknownsTarget

/-!
# Upwind Conservation Target

Local conservation in the example, for the actual upwind flux.
The two cells share the same nondegenerate geometric face. Their normals are
the outward unit supporting normals supplied by the polygon mesh, and their
neighbours are the mesh's reciprocal neighbours. Both fluxes use the same
spatial C1 velocity, its constant-time lift, time level and unknown family.
The assertion covers every real family of states independently of the relation.


-/

set_option autoImplicit false

noncomputable section

namespace NumStability.FiniteVolume.DiscreteModels

open NumStability.FiniteVolume.Planar

/-- Local conservation in the example, for the actual upwind flux.
The two cells share the same nondegenerate geometric face. Their normals are
the outward unit supporting normals supplied by the polygon mesh, and their
neighbours are the mesh's reciprocal neighbours. Both fluxes use the same
spatial C1 velocity, its constant-time lift, time level and unknown family.
The assertion covers every real family of states independently of the relation. -/
def upwindConservationTarget : Prop :=
  ∀ (Cell Face : Type) [DecidableEq Face]
    (M : Mesh Cell Face) (v : SpatialVelocity) (step : PositiveStep)
    (u : CellUnknowns Cell ℝ) (n : ℕ) (K L : Cell) (σ : Face),
      K ≠ L → σ ∈ M.faces K → σ ∈ M.faces L →
        upwindFlux M v step u n K σ = -upwindFlux M v step u n L σ

end NumStability.FiniteVolume.DiscreteModels
