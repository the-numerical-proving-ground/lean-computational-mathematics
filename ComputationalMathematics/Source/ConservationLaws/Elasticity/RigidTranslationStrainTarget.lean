/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Elasticity.StrainRotationModel
/-! A rigid translation has spatially constant displacement, hence zero strain. -/

namespace NumStability.ConservationLaws

/-- A translated material position `(x + a(t), y + b(t))` has displacement
`(a(t), b(t))`, zero spatial displacement gradient, and zero strain.
-/
def rigidTranslationStrainTarget : Prop :=
  ∀ (a b : ℝ → ℝ) (x y t : ℝ),
    let X : ℝ → ℝ → ℝ → ℝ := fun ξ _ τ => ξ + a τ
    let Y : ℝ → ℝ → ℝ → ℝ := fun _ η τ => η + b τ
    materialDisplacement X Y x y t = (a t, b t) ∧
      displacementGradient X Y x y t = 0 ∧
      infinitesimalStrain (displacementGradient X Y x y t) = 0


end NumStability.ConservationLaws
