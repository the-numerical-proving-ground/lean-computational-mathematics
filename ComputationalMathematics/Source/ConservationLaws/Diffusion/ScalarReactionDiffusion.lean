/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.ScalarReactionDiffusionTarget
import ComputationalMathematics.Source.ConservationLaws.Diffusion.ReactionDiffusion
import Mathlib.Tactic

/-!
# ScalarReactionDiffusion

Proof of the componentwise reaction-diffusion equation.
-/

open Set
namespace NumStability.ConservationLaws

theorem scalarReactionDiffusion : scalarReactionDiffusionTarget := by
  intro m q gradient qt qxx velocity diffusivity production x t spaceDomain
    hm hopen hx htime hspace hgradient
  dsimp only
  intro hbalance
  have h := reactionDiffusion m q gradient qt qxx velocity
    (fun _ => diffusivity) production x t spaceDomain
    hm hopen hx htime hspace hgradient hbalance
  simpa [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using h


end NumStability.ConservationLaws
