/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Geometry.DomainOfDependence
import ComputationalMathematics.Source.ConservationLaws.Advection.CharacteristicCurves

/-!
# Range of influence and

/. One initial point can influence only its
forward characteristic rays. The figure's three ordered speeds also order
their backward feet and forward rays.
-/

namespace NumStability

/-- The future space-time rays through one initial point, one for each
characteristic family. -/
def rangeOfInfluence {m : ℕ} (speeds : Fin m → ℝ)
    (origin : ℝ) : Set (ℝ × ℝ) :=
  {xt | 0 ≤ xt.2 ∧ ∃ p, xt.1 = characteristicCurve speeds p origin xt.2}

/-- Domain of dependence and range of influence are reciprocal at
nonnegative times. -/
theorem domain_iff_range {m : ℕ} (speeds : Fin m → ℝ)
    (origin X T : ℝ) (hT : 0 ≤ T) :
    origin ∈ domainOfDependence speeds X T ↔
      (X, T) ∈ rangeOfInfluence speeds origin := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨hT, p, ?_⟩
    dsimp [characteristicCurve]
    linarith
  · rintro ⟨_, p, hp⟩
    refine ⟨p, ?_⟩
    dsimp [characteristicCurve] at hp
    linarith

/-- Changing only the data at `origin` cannot change a solution value
outside all forward rays from that point. -/
theorem noInfluenceOutsideRays {m : ℕ}
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (speeds : Fin m → ℝ) (initialState₁ initialState₂ : ℝ → (Fin m → ℝ))
    (origin X T : ℝ) (hT : 0 ≤ T)
    (hagree : ∀ x, x ≠ origin → initialState₁ x = initialState₂ x)
    (houtside : (X, T) ∉ rangeOfInfluence speeds origin) :
    initialDataSolution eigenbasis speeds initialState₁ X T =
      initialDataSolution eigenbasis speeds initialState₂ X T := by
  apply initialDataSolution_dependsOnDomain
    eigenbasis speeds initialState₁ initialState₂ X T
  intro x hx
  apply hagree
  intro heq
  subst x
  exact houtside ((domain_iff_range speeds origin X T hT).mp hx)

/-- for `λ¹ < 0 < λ² < λ³` and positive time, the three backward
feet occur in reverse order and the three forward rays in speed order. -/
theorem waveInfluence_orderedRays
    (speeds : Fin 3 → ℝ) (X origin T : ℝ)
    (hleft : speeds 0 < 0) (hmiddle : 0 < speeds 1)
    (hright : speeds 1 < speeds 2) (hT : 0 < T) :
    X - speeds 2 * T < X - speeds 1 * T ∧
    X - speeds 1 * T < X - speeds 0 * T ∧
    characteristicCurve speeds 0 origin T < origin ∧
    origin < characteristicCurve speeds 1 origin T ∧
    characteristicCurve speeds 1 origin T <
      characteristicCurve speeds 2 origin T := by
  have h02 : speeds 0 < speeds 1 := lt_trans hleft hmiddle
  have h21T := mul_lt_mul_of_pos_right hright hT
  have h10T := mul_lt_mul_of_pos_right h02 hT
  have h0T := mul_neg_of_pos_of_neg hT hleft
  have h1T := mul_pos hmiddle hT
  dsimp [characteristicCurve]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith


end NumStability
