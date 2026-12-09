/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAdvection

/-!
# Linear advection on relative domains

Compatible spatial and temporal slices of a translated profile have derivative
witnesses satisfying the advection equation. Derivatives are taken within the
specified sets. No uniqueness of derivative values on arbitrary sets is asserted.
-/

namespace NumStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Selected partial derivative witnesses satisfy advection on relative slices. -/
def IsLinearAdvectionSolutionWithinAt (q : ℝ → ℝ → E) (speed x t : ℝ)
    (spaceDomain timeDomain : Set ℝ) : Prop :=
  ∃ qt qx : E,
    HasDerivWithinAt (fun τ => q x τ) qt timeDomain t ∧
    HasDerivWithinAt (fun ξ => q ξ t) qx spaceDomain x ∧
    qt + speed • qx = 0

/-- A profile derivative gives advection witnesses on compatible relative domains. -/
theorem travelingWave_isLinearAdvectionSolutionWithinAt
    {profile : ℝ → E} {profileDerivative : E} (speed x t : ℝ)
    (spaceDomain timeDomain profileDomain : Set ℝ)
    (hspace : Set.MapsTo (fun ξ => ξ - speed * t) spaceDomain profileDomain)
    (htime : Set.MapsTo (fun τ => x - speed * τ) timeDomain profileDomain)
    (hprofile : HasDerivWithinAt profile profileDerivative profileDomain (x - speed * t)) :
    IsLinearAdvectionSolutionWithinAt (travelingWave profile speed) speed x t
      spaceDomain timeDomain := by
  refine ⟨(-speed) • profileDerivative, profileDerivative, ?_, ?_, ?_⟩
  · have ht : HasDerivAt (fun τ : ℝ => x - speed * τ) (-speed) t := by
      simpa using! (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul speed)
    change HasDerivWithinAt (profile ∘ fun τ : ℝ => x - speed * τ)
      ((-speed) • profileDerivative) timeDomain t
    exact HasDerivWithinAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (h := fun τ => x - speed * τ)
      t hprofile ht.hasDerivWithinAt htime
  · have hx : HasDerivAt (fun ξ : ℝ => ξ - speed * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (speed * t)
    have h := HasDerivWithinAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (h := fun ξ => ξ - speed * t)
      x hprofile hx.hasDerivWithinAt hspace
    rw [one_smul] at h
    exact h
  · rw [neg_smul, neg_add_cancel]

end NumStability
