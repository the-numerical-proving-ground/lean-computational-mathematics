/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.FirstOrderEquation

/-!
# Quasilinear system

Proof-free representation of the displayed first-order system and its
pointwise hyperbolicity criterion.
-/

namespace NumStability.ConservationLaws

/-- The homogeneous first-order equation with the source's principal matrix
`A(q,x,t)`. -/
def quasilinearTargetSystem {ι : Type*} [Fintype ι]
    (coefficient : (ι → ℝ) → ℝ → ℝ → Matrix ι ι ℝ) :
    FirstOrderEquation ι where
  admissibleStates := Set.univ
  principal := fun x t state => coefficient state x t
  forcing := fun _ _ _ => 0

/-- Hyperbolicity of at one state-space-time point, using the
actual principal matrix of that equation. -/
def hyperbolicAt {ι : Type*} [Fintype ι]
    (coefficient : (ι → ℝ) → ℝ → ℝ → Matrix ι ι ℝ)
    (state : ι → ℝ) (x t : ℝ) : Prop :=
  IsRealHyperbolicMatrix ((quasilinearTargetSystem coefficient).principal x t state)

/-- Classical solutionhood is `qₜ + A(q,x,t)qₓ = 0` with actual derivatives;
at a point, hyperbolicity means a complete real eigenbasis of that same
principal matrix. -/
def quasilinearTarget : Prop :=
  ∀ {ι : Type*} [Fintype ι]
      (coefficient : (ι → ℝ) → ℝ → ℝ → Matrix ι ι ℝ)
      (state : ι → ℝ) (x t : ℝ),
    (hyperbolicAt coefficient state x t ↔
      IsRealHyperbolicMatrix (coefficient state x t)) ∧
      ∀ (q : ℝ → ℝ → (ι → ℝ)),
        ((quasilinearTargetSystem coefficient).IsClassicalSolutionAt q x t ↔
          ∃ timeDerivative spaceDerivative : ι → ℝ,
            HasDerivAt (fun τ => q x τ) timeDerivative t ∧
              HasDerivAt (fun ξ => q ξ t) spaceDerivative x ∧
                timeDerivative +
                  (coefficient (q x t) x t).mulVec spaceDerivative = 0)

end NumStability.ConservationLaws
