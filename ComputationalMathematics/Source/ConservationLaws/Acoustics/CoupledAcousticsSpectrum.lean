/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.CoupledAcoustics
import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticWaveStrengths

/-!
# Spectrum and waves of the coupled acoustic-tracer system

 and,.
The source prints `r¹` twice in the relation; the third vector's checked
eigenpair is recorded separately from a formal refutation of that label.
-/

namespace NumStability

/-- The three speeds of. -/
def coupledAcousticsSpeeds
    (backgroundVelocity soundSpeed : ℝ) : Fin 3 → ℝ :=
  ![backgroundVelocity - soundSpeed,
    backgroundVelocity,
    backgroundVelocity + soundSpeed]

/-- The three displayed vectors, with the third assigned its corrected
family index. -/
def coupledAcousticsEigenvectors
    (density soundSpeed : ℝ) : Fin 3 → (Fin 3 → ℝ) :=
  ![![-acousticImpedance density soundSpeed, 1, 0],
    ![0, 0, 1],
    ![acousticImpedance density soundSpeed, 1, 0]]

/-- Each displayed vector is an eigenvector of the coupled matrix at its
corresponding speed. -/
theorem coupledAcoustics_eigenpairs
    (bulkModulus density backgroundVelocity soundSpeed : ℝ)
    (hdensity : density ≠ 0)
    (hbulk : bulkModulus = density * soundSpeed ^ 2) :
    ∀ p : Fin 3,
      (coupledAcousticsMatrix bulkModulus density backgroundVelocity).mulVec
        (coupledAcousticsEigenvectors density soundSpeed p) =
      coupledAcousticsSpeeds backgroundVelocity soundSpeed p •
        coupledAcousticsEigenvectors density soundSpeed p := by
  intro p
  subst bulkModulus
  funext i
  fin_cases p <;> fin_cases i <;>
    simp [coupledAcousticsMatrix,
      coupledAcousticsEigenvectors,
      coupledAcousticsSpeeds, acousticImpedance,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    field_simp [hdensity] <;>
    ring

/-- Positive sound speed orders the three families strictly. -/
theorem coupledAcousticsSpeeds_ordered
    (backgroundVelocity soundSpeed : ℝ) (hsound : 0 < soundSpeed) :
    StrictMono (coupledAcousticsSpeeds backgroundVelocity soundSpeed) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [coupledAcousticsSpeeds] at hij ⊢ <;>
    linarith

/-- The first and third vectors printed with the same `r¹` label differ
when impedance is positive. -/
theorem coupledAcoustics_printedThirdLabel_inconsistent
    (density soundSpeed : ℝ)
    (hZ : 0 < acousticImpedance density soundSpeed) :
    coupledAcousticsEigenvectors density soundSpeed 0 ≠
      coupledAcousticsEigenvectors density soundSpeed 2 := by
  intro heq
  have h := congrFun heq 0
  simp [coupledAcousticsEigenvectors] at h
  linarith

/-- The first vector cannot carry the third speed in a positive-sound-speed
medium. -/
theorem coupledAcoustics_firstVector_notThirdSpeed
    (bulkModulus density backgroundVelocity soundSpeed : ℝ)
    (hdensity : density ≠ 0)
    (hbulk : bulkModulus = density * soundSpeed ^ 2)
    (hsound : 0 < soundSpeed) :
    (coupledAcousticsMatrix bulkModulus density backgroundVelocity).mulVec
        (coupledAcousticsEigenvectors density soundSpeed 0) ≠
      coupledAcousticsSpeeds backgroundVelocity soundSpeed 2 •
        coupledAcousticsEigenvectors density soundSpeed 0 := by
  intro hthird
  have hfirst := coupledAcoustics_eigenpairs bulkModulus density
    backgroundVelocity soundSpeed hdensity hbulk 0
  rw [hfirst] at hthird
  have h := congrFun hthird 1
  simp [coupledAcousticsEigenvectors,
    coupledAcousticsSpeeds] at h
  linarith

/-- The acoustic strengths flank the independent tracer jump. -/
noncomputable def coupledAcousticsWaveStrengths
    (density soundSpeed deltaPressure deltaVelocity deltaTracer : ℝ) :
    Fin 3 → ℝ :=
  ![acousticWaveStrengths density soundSpeed deltaPressure deltaVelocity 0,
    deltaTracer,
    acousticWaveStrengths density soundSpeed deltaPressure deltaVelocity 1]

/-- explicit components of all three strengths. -/
theorem coupledAcousticsWaveStrengths_formula
    (density soundSpeed deltaPressure deltaVelocity deltaTracer : ℝ)
    (hZ : 0 < acousticImpedance density soundSpeed) :
    coupledAcousticsWaveStrengths density soundSpeed
        deltaPressure deltaVelocity deltaTracer =
      ![(-deltaPressure + acousticImpedance density soundSpeed * deltaVelocity) /
          (2 * acousticImpedance density soundSpeed),
        deltaTracer,
        (deltaPressure + acousticImpedance density soundSpeed * deltaVelocity) /
          (2 * acousticImpedance density soundSpeed)] := by
  unfold coupledAcousticsWaveStrengths
  rw [ConservationLaws.acousticWaveStrengthsFormula density soundSpeed
    deltaPressure deltaVelocity hZ]
  rfl

/-- These three strengths reconstruct every pressure-velocity-tracer jump. -/
theorem coupledAcousticsWaveStrengths_reconstruct
    (density soundSpeed deltaPressure deltaVelocity deltaTracer : ℝ)
    (hZ : 0 < acousticImpedance density soundSpeed) :
    ∑ p : Fin 3,
      coupledAcousticsWaveStrengths density soundSpeed
        deltaPressure deltaVelocity deltaTracer p •
        coupledAcousticsEigenvectors density soundSpeed p =
      ![deltaPressure, deltaVelocity, deltaTracer] := by
  rw [coupledAcousticsWaveStrengths_formula density soundSpeed
    deltaPressure deltaVelocity deltaTracer hZ]
  have hne : acousticImpedance density soundSpeed ≠ 0 := ne_of_gt hZ
  funext i
  fin_cases i <;>
    simp [coupledAcousticsEigenvectors, Fin.sum_univ_succ] <;>
    field_simp [hne] <;>
    ring

/-- The acoustic families' strengths and directions do not involve the
passive tracer. -/
theorem coupledAcoustics_acousticWaves_independentOfTracer
    (density soundSpeed deltaPressure deltaVelocity deltaTracer₁ deltaTracer₂ : ℝ) :
    coupledAcousticsWaveStrengths density soundSpeed
        deltaPressure deltaVelocity deltaTracer₁ 0 =
      coupledAcousticsWaveStrengths density soundSpeed
        deltaPressure deltaVelocity deltaTracer₂ 0 ∧
    coupledAcousticsWaveStrengths density soundSpeed
        deltaPressure deltaVelocity deltaTracer₁ 2 =
      coupledAcousticsWaveStrengths density soundSpeed
        deltaPressure deltaVelocity deltaTracer₂ 2 ∧
    coupledAcousticsEigenvectors density soundSpeed 0 2 = 0 ∧
    coupledAcousticsEigenvectors density soundSpeed 2 2 = 0 := by
  simp [coupledAcousticsWaveStrengths,
    coupledAcousticsEigenvectors]

/-- The second wave changes only tracer and travels at the fluid speed. -/
theorem coupledAcoustics_contactWave
    (density soundSpeed backgroundVelocity deltaPressure deltaVelocity
      deltaTracer : ℝ) :
    coupledAcousticsWaveStrengths density soundSpeed
        deltaPressure deltaVelocity deltaTracer 1 •
        coupledAcousticsEigenvectors density soundSpeed 1 =
      ![0, 0, deltaTracer] ∧
    coupledAcousticsSpeeds backgroundVelocity soundSpeed 1 =
      backgroundVelocity := by
  simp [coupledAcousticsWaveStrengths,
    coupledAcousticsEigenvectors,
    coupledAcousticsSpeeds]

/-- the speed signs in positive subsonic and supersonic flow. -/
theorem coupledAcoustics_eigenbasis_and_speeds
    (backgroundVelocity soundSpeed : ℝ)
    (hbackground : 0 < backgroundVelocity) (hsound : 0 < soundSpeed) :
    (backgroundVelocity < soundSpeed →
      coupledAcousticsSpeeds backgroundVelocity soundSpeed 0 < 0 ∧
      0 < coupledAcousticsSpeeds backgroundVelocity soundSpeed 1 ∧
      0 < coupledAcousticsSpeeds backgroundVelocity soundSpeed 2) ∧
    (soundSpeed < backgroundVelocity →
      0 < coupledAcousticsSpeeds backgroundVelocity soundSpeed 0 ∧
      0 < coupledAcousticsSpeeds backgroundVelocity soundSpeed 1 ∧
      0 < coupledAcousticsSpeeds backgroundVelocity soundSpeed 2) := by
  simp [coupledAcousticsSpeeds]
  constructor
  · intro h
    refine ⟨h, hbackground, ?_⟩
    linarith
  · intro h
    refine ⟨h, hbackground, ?_⟩
    linarith


end NumStability
