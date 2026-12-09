/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.WaveAcousticsSimilarityTarget

/-!
# First Order Wave Eigenpairs Target

This module proves the eigenpairs of the first-order wave matrix
and its similarity to the stationary acoustics matrix. The claim is
about matrices at positive reference density and bulk modulus; it does not
identify the wave derivative state directly with the acoustics field state.
-/

namespace NumStability.ConservationLaws

/-- The two explicit eigenpairs of the relation, together with an invertible
diagonal similarity to the stationary acoustics matrix. -/
def firstOrderWaveEigenpairsTarget : Prop :=
  ∀ (bulkModulus density : ℝ), 0 < bulkModulus → 0 < density →
    let speed := Real.sqrt (bulkModulus / density)
    let wave := waveFirstOrderMatrix speed
    let left : Fin 2 → ℝ := ![-speed, 1]
    let right : Fin 2 → ℝ := ![speed, 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, density]
    let SInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, density⁻¹]
    0 < speed ∧
      wave.mulVec left = (-speed) • left ∧ left ≠ 0 ∧
      wave.mulVec right = speed • right ∧ right ≠ 0 ∧
      S * SInv = 1 ∧ SInv * S = 1 ∧
      wave = S * linearAcousticsMatrix bulkModulus density * SInv

end NumStability.ConservationLaws
