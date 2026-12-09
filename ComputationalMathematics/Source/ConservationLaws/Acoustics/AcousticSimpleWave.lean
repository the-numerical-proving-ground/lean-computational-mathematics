/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticInitialData
import ComputationalMathematics.Analysis.PartialDifferentialEquations.EigenmodeWaves
import ComputationalMathematics.Analysis.PartialDifferentialEquations.Transport.UniformAdvection

/-!
# A right-moving acoustic simple wave

/. If the left-going strength is constant,
only the right-going profile varies. The translated state exists for arbitrary
initial data; differentiable data give the classical vector advection PDE.
-/

namespace NumStability

/-- Constant left strength reduces the two-wave state to a constant left
eigenvector component and a translated right eigenvector component. -/
theorem acousticSimpleWave_formula
    (density soundSpeed : ℝ) (initialPressure initialVelocity : ℝ → ℝ)
    (leftConstant : ℝ)
    (hleft : ∀ ξ, acousticWaveStrengths density soundSpeed
      (initialPressure ξ) (initialVelocity ξ) 0 = leftConstant)
    (x t : ℝ) :
    acousticInitialDataSolution density soundSpeed
      initialPressure initialVelocity x t =
    leftConstant • linearAcousticsLeftEigenvector density soundSpeed +
      (acousticWaveStrengths density soundSpeed
        (initialPressure (x - soundSpeed * t))
        (initialVelocity (x - soundSpeed * t)) 1) •
        linearAcousticsRightEigenvector density soundSpeed := by
  let R := linearAcousticsEigenvectorMatrix density soundSpeed
  have hsum (a b : ℝ) : R.mulVec ![a, b] =
      a • linearAcousticsLeftEigenvector density soundSpeed +
      b • linearAcousticsRightEigenvector density soundSpeed := by
    funext j
    fin_cases j
    · simp [R, linearAcousticsEigenvectorMatrix,
        linearAcousticsLeftEigenvector, linearAcousticsRightEigenvector,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [R, linearAcousticsEigenvectorMatrix,
        linearAcousticsLeftEigenvector, linearAcousticsRightEigenvector,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change R.mulVec ![_, _] = _
  rw [hsum, hleft]

/-- The resulting state travels uniformly to the right at the sound speed,
including when the varying initial profile is nonsmooth. -/
theorem acousticSimpleWave_uniformAdvection
    (density soundSpeed : ℝ) (initialPressure initialVelocity : ℝ → ℝ)
    (leftConstant : ℝ)
    (hleft : ∀ ξ, acousticWaveStrengths density soundSpeed
      (initialPressure ξ) (initialVelocity ξ) 0 = leftConstant) :
    IsUniformAdvection
      (acousticInitialDataSolution density soundSpeed
        initialPressure initialVelocity) soundSpeed := by
  intro x t
  rw [acousticSimpleWave_formula density soundSpeed
      initialPressure initialVelocity leftConstant hleft (x + soundSpeed * t) t,
    acousticSimpleWave_formula density soundSpeed
      initialPressure initialVelocity leftConstant hleft x 0]
  simp [show x + soundSpeed * t - soundSpeed * t = x by ring]

/-- With differentiable initial data the full acoustic state satisfies the
one-way vector equation `qₜ + c₀qₓ = 0`. -/
theorem acousticSimpleWave_classicalAdvection
    (density soundSpeed : ℝ) (initialPressure initialVelocity : ℝ → ℝ)
    (leftConstant : ℝ)
    (hleft : ∀ ξ, acousticWaveStrengths density soundSpeed
      (initialPressure ξ) (initialVelocity ξ) 0 = leftConstant)
    (hZ : 0 < acousticImpedance density soundSpeed)
    (hdiff : Differentiable ℝ (fun ξ => ![initialPressure ξ, initialVelocity ξ])) :
    IsLinearAdvectionSolution
      (acousticInitialDataSolution density soundSpeed
        initialPressure initialVelocity) soundSpeed := by
  have htransport := acousticSimpleWave_uniformAdvection
    density soundSpeed initialPressure initialVelocity leftConstant hleft
  apply htransport.isLinearAdvectionSolution
  have hzero : (fun ξ => acousticInitialDataSolution density soundSpeed
      initialPressure initialVelocity ξ 0) =
      (fun ξ => ![initialPressure ξ, initialVelocity ξ]) := by
    funext ξ
    exact acousticInitialDataSolution_initial
      density soundSpeed initialPressure initialVelocity hZ ξ
  rw [hzero]
  exact hdiff

/-- Each isolated acoustic eigenmode keeps its profile while traveling, and
its pressure and velocity obey the indicated left/right relation. -/
theorem acousticPureWaveRelations (profile : ℝ → ℝ) :
    (IsPureEigenmodeWave
      (eigenmodeTravelingWave profile (-(1 / 2 : ℝ))
        (linearAcousticsLeftEigenvector 1 (1 / 2)))
      (-(1 / 2 : ℝ)) (linearAcousticsLeftEigenvector 1 (1 / 2))) ∧
    (IsPureEigenmodeWave
      (eigenmodeTravelingWave profile (1 / 2 : ℝ)
        (linearAcousticsRightEigenvector 1 (1 / 2)))
      (1 / 2 : ℝ) (linearAcousticsRightEigenvector 1 (1 / 2))) ∧
    (∀ x t,
      (eigenmodeTravelingWave profile (-(1 / 2 : ℝ))
        (linearAcousticsLeftEigenvector 1 (1 / 2)) x t) 0 =
      -(eigenmodeTravelingWave profile (-(1 / 2 : ℝ))
        (linearAcousticsLeftEigenvector 1 (1 / 2)) x t) 1 / 2) ∧
    (∀ x t,
      (eigenmodeTravelingWave profile (1 / 2 : ℝ)
        (linearAcousticsRightEigenvector 1 (1 / 2)) x t) 0 =
      (eigenmodeTravelingWave profile (1 / 2 : ℝ)
        (linearAcousticsRightEigenvector 1 (1 / 2)) x t) 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isPureEigenmodeWave_iff_exists_eq_eigenmodeTravelingWave
      _ _ _).2 ⟨profile, rfl⟩
  · exact (isPureEigenmodeWave_iff_exists_eq_eigenmodeTravelingWave
      _ _ _).2 ⟨profile, rfl⟩
  · intro x t
    simp [eigenmodeTravelingWave, linearAcousticsLeftEigenvector]
    ring
  · intro x t
    simp [eigenmodeTravelingWave, linearAcousticsRightEigenvector]
    ring

end NumStability
