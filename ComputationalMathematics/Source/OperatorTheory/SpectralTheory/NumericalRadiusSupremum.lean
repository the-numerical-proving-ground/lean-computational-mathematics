/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.NumericalRadiusDefinition
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.NumericalRadiusSupremumSpec

/-! # Numerical Radius Supremum -/

set_option autoImplicit false

namespace NumStability.OperatorTheory

theorem numericalRadiusSupremum : Specifications.numericalRadiusSupremum := by
  intro H _ _ _ A r
  classical
  by_cases hSphere : ∃ x : H, ‖x‖ = 1
  · obtain ⟨x, hx⟩ := hSphere
    have hx0 : x ≠ 0 := by
      intro h
      simp [h] at hx
    let : Nontrivial H := ⟨⟨x, 0, hx0⟩⟩
    have radiusLUB : IsLUB ((fun z : ℂ => ‖z‖) '' A.numericalRange) (numericalRadius A) :=
      (numericalRadius_isGreatest_norm_image A).isLUB
    exact ⟨fun h => ⟨⟨x, hx⟩, h.unique radiusLUB⟩, fun ⟨_, equality⟩ => equality ▸ radiusLUB⟩
  · have empty : A.numericalRange = ∅ := by
      ext z
      constructor
      · rintro ⟨x, hx, _⟩
        exact (hSphere ⟨x, hx⟩).elim
      · simp
    constructor
    · rw [empty, Set.image_empty]
      intro h
      linarith [h.2 (by simp : r - 1 ∈ upperBounds (∅ : Set ℝ))]
    · exact fun h => (hSphere h.1).elim

end NumStability.OperatorTheory
