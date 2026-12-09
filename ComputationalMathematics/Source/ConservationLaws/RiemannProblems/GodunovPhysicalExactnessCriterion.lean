/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.ScalarUpwindExactAverages
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.GodunovSonicExactAverages
import ComputationalMathematics.Source.ConservationLaws.Acoustics.GodunovAcousticExactAverages
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.LinearGodunovCharacteristicStep
import ComputationalMathematics.Source.ConservationLaws.Advection.LaxFriedrichsOrderWitness
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.UpwindWavePropagation
import ComputationalMathematics.Source.ConservationLaws.Acoustics.GodunovAcousticAlignment

/-!
# Physical exactness criteria for

Exactness predicates and characteristic-alignment criteria for the selected
physical acoustic Godunov update.
-/

namespace NumStability

/-- Universal exactness of the selected certified physical acoustic Godunov
update, initialized with actual averages of arbitrary characteristic profiles.
The invertible acoustic basis parametrizes every locally integrable physical
initial pressure--velocity field. Time, mesh, and background are fixed parameters;
the profile is universally quantified. -/
def IsPhysicalAcousticGodunovExact
    (density soundSpeed : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0)
    (background width : ℝ) (hwidth : 0 < width) (timeStep : ℝ) : Prop :=
  ∀ (profile : ℝ → Fin 2 → ℝ),
    (∀ a b, IntervalIntegrable profile MeasureTheory.volume a b) →
    ∀ (t : ℝ) (j : ℤ),
    let basis := acousticEigenbasis density soundSpeed himpedance
    let old := sonicExactCellAverage density soundSpeed himpedance
      background width hwidth profile t
    let coefficient := convectedLinearAcousticsMatrix
      (density * soundSpeed ^ 2) density background
    let method := linearRectangleRiemannInterfaceFluxMethod coefficient
      (acoustic_hyperbolic density soundSpeed background himpedance)
      basis (acousticSpeeds background soundSpeed)
      (acousticEigenbasis_eigen density soundSpeed background himpedance)
    conservativeFluxDifferenceUpdateInt (timeStep / width) old
      (rectangleRiemannInterfaceFlux method old (fun _ => True.intro)) j =
      sonicExactCellAverage density soundSpeed himpedance
        background width hwidth profile (t + timeStep) j

/-- Complete physical-data exactness criterion for the convected acoustic
system. The nonzero-background cases are precisely the two sonic cases. -/
def PhysicalAcousticGodunovExactnessCriterion : Prop :=
  ∀ (density soundSpeed background width timeStep : ℝ)
    (_hsound : 0 < soundSpeed) (hwidth : 0 < width) (_htime : 0 < timeStep)
    (himpedance : 0 < acousticImpedance density soundSpeed),
    IsPhysicalAcousticGodunovExact density soundSpeed
      (ne_of_gt himpedance) background width hwidth timeStep ↔
    (background = 0 ∧ soundSpeed * timeStep = width) ∨
      ((background = soundSpeed ∨ background = -soundSpeed) ∧
        2 * soundSpeed * timeStep = width)

end NumStability

namespace NumStability

/-- The selected signed Godunov/upwind step inherits the canonical quadratic
necessity test through its verified characteristic recurrence. -/
theorem signedUpwindQuadraticExactnessNecessity
    (width timeStep speed : ℝ) (hwidth : 0 < width) (htime : 0 < timeStep)
    (hexact : upwindWavePropagationSignedUpwindStep timeStep width speed
      (quadraticCellAverage width) 0 =
      oneDimensionalCellAverage (fun x : ℝ => (x-speed*timeStep)^2)
        (-width/2) (width/2)) :
    IsGridAlignedSpeed speed timeStep width := by
  apply signedUpwind_quadraticAverage_exactness_necessity width timeStep speed hwidth htime
  rw [signedUpwindStep_eq_weighted_wave_jumps] at hexact
  norm_num [quadraticCellAverage, leftWaveJump,
    rightWaveJump] at hexact
  simp only [positiveVelocity, negativeVelocity] at hexact
  convert hexact using 1
  ring

theorem acousticGodunov_exactness_iff :
    PhysicalAcousticGodunovExactnessCriterion := by
  intro density soundSpeed background width timeStep hsound hwidth htime himpedance
  let basis := acousticEigenbasis density soundSpeed (ne_of_gt himpedance)
  let speeds := acousticSpeeds background soundSpeed
  let coefficient := convectedLinearAcousticsMatrix (density*soundSpeed^2) density background
  constructor
  · intro hexact
    let profile : ℝ → Fin 2 → ℝ := fun x _ => (x+width/2)^2
    have hprofile : ∀ a b, IntervalIntegrable profile MeasureTheory.volume a b :=
      (continuous_pi (fun _ => (continuous_id.add continuous_const).pow 2)).intervalIntegrable
    let old := sonicExactCellAverage density soundSpeed (ne_of_gt himpedance)
      background width hwidth profile 0
    have hstep := hexact profile hprofile 0 0
    dsimp only at hstep
    rw [linearGodunovWaveStep_selected] at hstep
    have halign (p : Fin 2) : IsGridAlignedSpeed (speeds p) timeStep width := by
      have hcoord := congrArg (fun state => basis.equivFun state p) hstep
      dsimp only [basis] at hcoord
      rw [linearGodunovWaveStep_characteristic] at hcoord
      have hav (j : ℤ) : basis.equivFun (old j) p = quadraticCellAverage width j := by
        dsimp only [basis, old]
        rw [sonicExactCellAverage_coordinates density soundSpeed
          (ne_of_gt himpedance) background width hwidth profile hprofile 0 j p]
        simp only [mul_zero]
        change CFLUnitShift.averaged width hwidth
          (fun x : ℝ => fun _ : Fin 2 => (x+width/2)^2) 0 j p = _
        rw [CFLUnitShift.averaged_quadratic_offset width hwidth 0 j p]
        simp only [sub_zero, quadraticCellAverage]
      have hnext : basis.equivFun
          (sonicExactCellAverage density soundSpeed (ne_of_gt himpedance)
            background width hwidth profile (0+timeStep) 0) p =
          oneDimensionalCellAverage (fun x : ℝ => (x-speeds p*timeStep)^2)
            (-width/2) (width/2) := by
        dsimp only [basis]
        rw [sonicExactCellAverage_coordinates density soundSpeed
          (ne_of_gt himpedance) background width hwidth profile hprofile (0+timeStep) 0 p]
        rw [CFLUnitShift.averaged_quadratic_offset]
        have ht := translatedQuadraticAverage 0 width (speeds p*timeStep) hwidth
        simp only [zero_sub, zero_add] at ht
        rw [neg_div, ht]
        simp only [Int.cast_zero, zero_mul, zero_sub, zero_add]
        rfl
      change basis.equivFun (old 0) p - timeStep/width *
        (positiveVelocity (speeds p) *
          (basis.equivFun (old 0) p-basis.equivFun (old (0-1)) p) +
        negativeVelocity (speeds p) *
          (basis.equivFun (old (0+1)) p-basis.equivFun (old 0) p)) = _ at hcoord
      simp only [hav] at hcoord
      rw [hnext] at hcoord
      apply signedUpwindQuadraticExactnessNecessity width timeStep (speeds p)
        hwidth htime
      rw [signedUpwindStep_eq_weighted_wave_jumps]
      exact hcoord
    have hleft : IsGridAlignedSpeed (background-soundSpeed) timeStep width := by
      simpa [speeds, acousticSpeeds] using halign 0
    have hright : IsGridAlignedSpeed (background+soundSpeed) timeStep width := by
      simpa [speeds, acousticSpeeds] using halign 1
    have hclass := acousticGridAlignment_classification background soundSpeed
      timeStep width hsound htime hwidth hleft hright
    rcases hclass with hzero | hpos | hneg
    · left
      refine ⟨hzero, ?_⟩
      rw [hzero] at hright
      rcases hright with hn | hz | hp <;> nlinarith [mul_pos hsound htime]
    · right
      refine ⟨Or.inl hpos, ?_⟩
      rw [hpos] at hright
      rcases hright with hn | hz | hp <;> nlinarith [mul_pos hsound htime]
    · right
      refine ⟨Or.inr hneg, ?_⟩
      rw [hneg] at hleft
      rcases hleft with hn | hz | hp <;> nlinarith [mul_pos hsound htime]
  · intro hconfiguration
    have hboth : IsGridAlignedSpeed (background-soundSpeed) timeStep width ∧
        IsGridAlignedSpeed (background+soundSpeed) timeStep width := by
      rcases hconfiguration with ⟨hzero, hcfl⟩ | ⟨hsonic, hcfl⟩
      · rw [hzero]
        exact ⟨Or.inl (by nlinarith), Or.inr (Or.inr (by nlinarith))⟩
      · rcases hsonic with hpos | hneg
        · rw [hpos]
          exact ⟨Or.inr (Or.inl (by ring)), Or.inr (Or.inr (by nlinarith))⟩
        · rw [hneg]
          exact ⟨Or.inl (by nlinarith), Or.inr (Or.inl (by ring))⟩
    have halign (p : Fin 2) : IsGridAlignedSpeed (speeds p) timeStep width := by
      fin_cases p
      · simpa [speeds, acousticSpeeds] using hboth.1
      · simpa [speeds, acousticSpeeds] using hboth.2
    intro profile hprofile t j
    dsimp only
    rw [linearGodunovWaveStep_selected]
    apply basis.equivFun.injective
    funext p
    rw [linearGodunovWaveStep_characteristic]
    dsimp only [basis]
    simp only [sonicExactCellAverage_coordinates density soundSpeed
      (ne_of_gt himpedance) background width hwidth profile hprofile]
    have hs := signedUpwind_exact_average_of_gridAligned width timeStep (speeds p)
      hwidth htime (halign p) profile hprofile (speeds p*t) j p
    have htravel : speeds p*(t+timeStep)=speeds p*t+speeds p*timeStep := by ring
    rw [htravel]
    exact hs

end NumStability
