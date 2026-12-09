/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticInitialData
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.LinearRiemannSolution

/-!
# A compact pressure pulse splits into two acoustic waves

/. The initial pressure is one on the closed
interval `[1,2]` and zero outside, while initial velocity vanishes.
-/

namespace NumStability

open MeasureTheory

/-- The initial pressure field for. -/
noncomputable def acousticWaveSolutionInitialPressure (x : ℝ) : ℝ :=
  if 1 ≤ x ∧ x ≤ 2 then 1 else 0

/-- The initial velocity field for. -/
@[nolint unusedArguments]
def acousticWaveSolutionInitialVelocity (_x : ℝ) : ℝ := 0

/-- The solution field for. -/
noncomputable def acousticWaveSolutionSolution
    (density soundSpeed : ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  acousticInitialDataSolution density soundSpeed
    acousticWaveSolutionInitialPressure acousticWaveSolutionInitialVelocity x t

/-- Reusable two-wave formula for arbitrary zero-velocity acoustic initial
pressure. Discontinuous profiles are allowed. -/
theorem acousticZeroVelocity_formula
    (density soundSpeed : ℝ)
    (hZ : acousticImpedance density soundSpeed ≠ 0)
    (initialPressure : ℝ → ℝ) (x t : ℝ) :
    acousticInitialDataSolution density soundSpeed
        initialPressure (fun _ => 0) x t =
      ![(initialPressure (x + soundSpeed * t) +
          initialPressure (x - soundSpeed * t)) / 2,
        (initialPressure (x - soundSpeed * t) -
          initialPressure (x + soundSpeed * t)) /
          (2 * acousticImpedance density soundSpeed)] := by
  have hdensity : density ≠ 0 := by
    intro h
    apply hZ
    simp [acousticImpedance, h]
  have hspeed : soundSpeed ≠ 0 := by
    intro h
    apply hZ
    simp [acousticImpedance, h]
  ext i
  fin_cases i <;>
    simp [acousticInitialDataSolution,
      acousticWaveStrengths, linearAcousticsEigenvectorMatrix,
      linearAcousticsEigenvectorMatrixInverse, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, acousticImpedance,
      smul_eq_mul] <;>
    field_simp [hdensity, hspeed] ; ring

/-- The two pulses translate in opposite directions. The formula is
pointwise, including the values inherited from the closed initial interval. -/
theorem solution_formula
    (density soundSpeed : ℝ)
    (hZ : acousticImpedance density soundSpeed ≠ 0)
    (x t : ℝ) :
    acousticWaveSolutionSolution density soundSpeed x t =
      ![(acousticWaveSolutionInitialPressure (x + soundSpeed * t) +
          acousticWaveSolutionInitialPressure (x - soundSpeed * t)) / 2,
        (acousticWaveSolutionInitialPressure (x - soundSpeed * t) -
          acousticWaveSolutionInitialPressure (x + soundSpeed * t)) /
          (2 * acousticImpedance density soundSpeed)] := by
  simpa only [acousticWaveSolutionSolution,
    acousticWaveSolutionInitialVelocity] using!
    acousticZeroVelocity_formula density soundSpeed hZ
      acousticWaveSolutionInitialPressure x t

/-- The constructed solution recovers the source's pulse and zero velocity
at initial time. -/
theorem solution_initial
    (density soundSpeed : ℝ)
    (hZ : 0 < acousticImpedance density soundSpeed) (x : ℝ) :
    acousticWaveSolutionSolution density soundSpeed x 0 =
      ![acousticWaveSolutionInitialPressure x, 0] := by
  simpa [acousticWaveSolutionSolution, acousticWaveSolutionInitialVelocity] using
    (acousticInitialDataSolution_initial density soundSpeed
      acousticWaveSolutionInitialPressure acousticWaveSolutionInitialVelocity hZ x)

theorem initialPressure_support (x : ℝ) :
    acousticWaveSolutionInitialPressure x = 1 ↔ 1 ≤ x ∧ x ≤ 2 := by
  simp [acousticWaveSolutionInitialPressure]

/-- The compact step profile is integrable on every finite interval. -/
theorem initialPressure_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable acousticWaveSolutionInitialPressure volume a b := by
  rw [intervalIntegrable_iff]
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.uIoc a b)) :=
    (intervalIntegrable_const (a := a) (b := b) (c := (1 : ℝ))).def'
  have hpressure : acousticWaveSolutionInitialPressure =
      (Set.Icc (1 : ℝ) 2).indicator (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hx]
      exact ite_eq_left hx
    · rw [Set.indicator_of_notMem hx]
      exact ite_eq_right hx
  rw [hpressure]
  exact hc.indicator measurableSet_Icc

/-- The left-going wave strength for. -/
noncomputable def leftStrength
    (density soundSpeed : ℝ) (x : ℝ) : ℝ :=
  (-(1 / (2 * acousticImpedance density soundSpeed))) *
    acousticWaveSolutionInitialPressure x

/-- The right-going wave strength for. -/
noncomputable def rightStrength
    (density soundSpeed : ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * acousticImpedance density soundSpeed)) *
    acousticWaveSolutionInitialPressure x

theorem leftStrength_intervalIntegrable
    (density soundSpeed a b : ℝ) :
    IntervalIntegrable
      (leftStrength density soundSpeed) volume a b := by
  exact (initialPressure_intervalIntegrable a b).const_mul _

theorem rightStrength_intervalIntegrable
    (density soundSpeed a b : ℝ) :
    IntervalIntegrable
      (rightStrength density soundSpeed) volume a b := by
  exact (initialPressure_intervalIntegrable a b).const_mul _

/-- The wave representation of the solution for. -/
noncomputable def waveSolution
    (density soundSpeed : ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  eigenmodeTravelingWave (leftStrength density soundSpeed)
    (-soundSpeed) (linearAcousticsLeftEigenvector density soundSpeed) x t +
  eigenmodeTravelingWave (rightStrength density soundSpeed)
    soundSpeed (linearAcousticsRightEigenvector density soundSpeed) x t

theorem waveSolution_weak
    (bulkModulus density soundSpeed : ℝ)
    (hdensity : density ≠ 0)
    (hmaterial : bulkModulus = density * soundSpeed ^ 2) :
    IsRectangleConservationLawSolution
      (waveSolution density soundSpeed)
      (linearAcousticsMatrix bulkModulus density).mulVec := by
  let q : Fin 2 → ℝ → ℝ → (Fin 2 → ℝ) :=
    ![eigenmodeTravelingWave (leftStrength density soundSpeed)
        (-soundSpeed) (linearAcousticsLeftEigenvector density soundSpeed),
      eigenmodeTravelingWave (rightStrength density soundSpeed)
        soundSpeed (linearAcousticsRightEigenvector density soundSpeed)]
  have hq : ∀ p, IsRectangleConservationLawSolution (q p)
      (linearAcousticsMatrix bulkModulus density).mulVec := by
    intro p
    fin_cases p
    · exact eigenmodeTravelingWave_isRectangleSolution _ _
        (leftStrength_intervalIntegrable density soundSpeed)
        _ _ (linearAcousticsMatrix_mulVec_leftEigenvector
          bulkModulus density soundSpeed hdensity hmaterial)
    · exact eigenmodeTravelingWave_isRectangleSolution _ _
        (rightStrength_intervalIntegrable density soundSpeed)
        _ _ (linearAcousticsMatrix_mulVec_rightEigenvector
          bulkModulus density soundSpeed hdensity hmaterial)
  simpa [waveSolution, q, Fin.sum_univ_succ] using!
    finite_sum_isRectangleSolution (linearAcousticsMatrix bulkModulus density) q hq

theorem waveSolution_eq
    (density soundSpeed : ℝ)
    (hZ : acousticImpedance density soundSpeed ≠ 0)
    (x t : ℝ) :
    waveSolution density soundSpeed x t =
      acousticWaveSolutionSolution density soundSpeed x t := by
  have hdensity : density ≠ 0 := by
    intro h
    apply hZ
    simp [acousticImpedance, h]
  have hspeed : soundSpeed ≠ 0 := by
    intro h
    apply hZ
    simp [acousticImpedance, h]
  rw [solution_formula density soundSpeed hZ x t]
  ext i
  fin_cases i <;>
    simp [waveSolution,
      leftStrength,
      rightStrength,
      eigenmodeTravelingWave, travelingWave,
      linearAcousticsLeftEigenvector,
      linearAcousticsRightEigenvector, Pi.add_apply,
      smul_eq_mul, acousticImpedance] <;>
    field_simp [hdensity, hspeed] ; ring

theorem solution_weak
    (bulkModulus density soundSpeed : ℝ)
    (hdensity : density ≠ 0)
    (hspeed : soundSpeed ≠ 0)
    (hmaterial : bulkModulus = density * soundSpeed ^ 2) :
    IsRectangleConservationLawSolution
      (acousticWaveSolutionSolution density soundSpeed)
      (linearAcousticsMatrix bulkModulus density).mulVec := by
  have hZ : acousticImpedance density soundSpeed ≠ 0 := by
    simp [acousticImpedance, hdensity, hspeed]
  have heq : waveSolution density soundSpeed =
      acousticWaveSolutionSolution density soundSpeed := by
    funext x t
    exact waveSolution_eq density soundSpeed hZ x t
  rw [← heq]
  exact waveSolution_weak
    bulkModulus density soundSpeed hdensity hmaterial

/-- The source's acoustic initial-value problem, including the discontinuous
initial pulse, in the rectangle weak conservation-law sense. -/
theorem fullSolution
    (bulkModulus density soundSpeed : ℝ)
    (hdensity : 0 < density) (hspeed : 0 < soundSpeed)
    (hmaterial : bulkModulus = density * soundSpeed ^ 2) :
    IsRectangleConservationLawSolution
        (acousticWaveSolutionSolution density soundSpeed)
        (linearAcousticsMatrix bulkModulus density).mulVec ∧
      (∀ x, acousticWaveSolutionSolution density soundSpeed x 0 =
        ![acousticWaveSolutionInitialPressure x, 0]) ∧
      (∀ x t, 0 < t → acousticWaveSolutionSolution density soundSpeed x t =
        ![(acousticWaveSolutionInitialPressure (x + soundSpeed * t) +
            acousticWaveSolutionInitialPressure (x - soundSpeed * t)) / 2,
          (acousticWaveSolutionInitialPressure (x - soundSpeed * t) -
            acousticWaveSolutionInitialPressure (x + soundSpeed * t)) /
            (2 * acousticImpedance density soundSpeed)]) := by
  have hZ : 0 < acousticImpedance density soundSpeed := by
    exact mul_pos hdensity hspeed
  refine ⟨solution_weak bulkModulus density soundSpeed
    hdensity.ne' hspeed.ne' hmaterial, ?_, ?_⟩
  · exact fun x => solution_initial density soundSpeed hZ x
  · exact fun x t _ => solution_formula
      density soundSpeed hZ.ne' x t


end NumStability
