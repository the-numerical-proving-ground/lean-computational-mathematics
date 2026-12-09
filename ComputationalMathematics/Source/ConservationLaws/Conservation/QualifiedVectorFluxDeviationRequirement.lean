/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.FluxLipschitzCondition
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Vector flux deviation requirements

The displayed right-then-left maximum controls one finite-dimensional vector
triple for its supplied real coefficient. The local characterization permits
the coefficient and neighborhood to depend on the fixed reference state.
Neither arbitrary-flux existence nor a global uniform coefficient is inferred.
Constant physical and numerical fluxes give a nonvacuous local instance.
-/

namespace NumStability
noncomputable section

def vectorFluxDeviationRequirementS06 {m : ℕ}
    (physicalFlux : (Fin m → ℝ) → Fin m → ℝ)
    (numericalFlux : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (L : ℝ) (reference left right : Fin m → ℝ) : Prop :=
  ‖numericalFlux left right - physicalFlux reference‖ ≤
    L * max ‖right-reference‖ ‖left-reference‖

def QualifiedVectorFluxDeviationSpecification : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ (physicalFlux : (Fin m → ℝ) → Fin m → ℝ)
      (numericalFlux : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ),
      (∀ (L : ℝ) (reference left right : Fin m → ℝ),
        vectorFluxDeviationRequirementS06 physicalFlux numericalFlux
            L reference left right ↔
          ‖numericalFlux left right - physicalFlux reference‖ ≤
            L * max ‖right-reference‖ ‖left-reference‖) ∧
      (∀ reference : Fin m → ℝ,
        IsFluxLipschitzAt physicalFlux numericalFlux reference ↔
          ∃ L radius : ℝ, 0 ≤ L ∧ 0 < radius ∧
            ∀ left right : Fin m → ℝ,
              ‖left-reference‖ < radius → ‖right-reference‖ < radius →
              vectorFluxDeviationRequirementS06 physicalFlux numericalFlux
                L reference left right) ∧
      (IsLocallyLipschitzFlux physicalFlux numericalFlux ↔
        ∀ reference : Fin m → ℝ, ∃ L radius : ℝ, 0 ≤ L ∧ 0 < radius ∧
          ∀ left right : Fin m → ℝ,
            ‖left-reference‖ < radius → ‖right-reference‖ < radius →
            vectorFluxDeviationRequirementS06 physicalFlux numericalFlux
              L reference left right)) ∧
    (∀ constant : Fin m → ℝ,
      IsLocallyLipschitzFlux (fun _ => constant) (fun _ _ => constant))

theorem vectorRequirementDefinition_exact_b786_s06 :
    QualifiedVectorFluxDeviationSpecification := by
  intro m _hm
  constructor
  · intro physicalFlux numericalFlux
    refine ⟨?_,?_,?_⟩
    · intro L reference left right
      rfl
    · intro reference
      simp only [IsFluxLipschitzAt,vectorFluxDeviationRequirementS06,max_comm]
    · simp only [IsLocallyLipschitzFlux,IsFluxLipschitzAt,
        vectorFluxDeviationRequirementS06,max_comm]
  · intro constant reference
    refine ⟨0,1,le_rfl,zero_lt_one,?_⟩
    intro left right _hleft _hright
    simp

end
end NumStability
