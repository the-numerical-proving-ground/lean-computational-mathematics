/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Elasticity.ElasticPressureWavesTarget
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# P-wave displacement and strain
-/

namespace NumStability.ConservationLaws

/-- The longitudinal traveling profile has only extensional infinitesimal strain. -/
theorem elasticPressureWavesPWave : pWaveTarget := by
  intro waveform compressionSpeed x y t slope hw
  dsimp only
  constructor
  · simp [materialDisplacement, currentMaterialLocation]
  · have hinner : HasDerivAt (fun ξ : ℝ => ξ - compressionSpeed * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (compressionSpeed * t)
    have hprofile : HasDerivAt
        (fun ξ : ℝ => waveform (ξ - compressionSpeed * t)) slope x := by
      simpa only [Function.comp_def, mul_one] using
        (HasDerivAt.comp (x := x) (h := fun ξ : ℝ => ξ - compressionSpeed * t) hw hinner)
    have hderiv : deriv (fun ξ : ℝ => waveform (ξ - compressionSpeed * t)) x = slope :=
      hprofile.deriv
    have hgrad : displacementGradient
        (fun ξ _ τ => ξ + waveform (ξ - compressionSpeed * τ))
        (fun _ η _ => η) x y t = !![slope, 0; 0, 0] := by
      simp [displacementGradient, materialDisplacement, currentMaterialLocation,
        hderiv]
    rw [hgrad]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [infinitesimalStrain, Matrix.smul_apply, Matrix.vecHead, Matrix.vecTail]
    ring

end NumStability.ConservationLaws
