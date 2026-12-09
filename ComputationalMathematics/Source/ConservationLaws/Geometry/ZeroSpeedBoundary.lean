/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Geometry.MachBoundary
import ComputationalMathematics.Source.ConservationLaws.Acoustics.CoupledAcousticsSpectrum

/-!
# Zero-speed characteristics at boundaries

A zero-speed family retains
its initial value at a fixed spatial point, so it requires no incoming datum
at either boundary.
-/

namespace NumStability

/-- The multiplicity of the zero eigenvalue in a finite speed family. -/
noncomputable def zeroSpeedCount
    {m : ℕ} (speeds : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun p => speeds p = 0).card

/-- Positive, negative, and zero characteristic families partition the system. -/
theorem boundaryCount_withZeroSpeeds
    {m : ℕ} (speeds : Fin m → ℝ) :
    leftInflowCount speeds +
      rightInflowCount speeds +
      zeroSpeedCount speeds = m := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun p => ¬ 0 < speeds p
  have hfirst : leftInflowCount speeds + S.card = m := by
    simpa [leftInflowCount, S] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun p => 0 < speeds p))
  have hneg : (S.filter fun p => speeds p < 0) =
      (Finset.univ.filter fun p : Fin m => speeds p < 0) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨not_lt.mpr h.le, h⟩
  have hzero : (S.filter fun p => ¬ speeds p < 0) =
      (Finset.univ.filter fun p : Fin m => speeds p = 0) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨hnpos, hnneg⟩
      exact le_antisymm (le_of_not_gt hnpos) (le_of_not_gt hnneg)
    · intro hz
      simp [hz]
  have hsecond : rightInflowCount speeds +
      zeroSpeedCount speeds = S.card := by
    simpa [rightInflowCount, zeroSpeedCount,
      ← hneg, ← hzero] using
      (Finset.card_filter_add_card_filter_not
        (s := S) (p := fun p => speeds p < 0))
  omega

/-- A zero-speed characteristic is stationary. -/
theorem zeroSpeed_stationary
    {E : Type*} (profile : ℝ → E) (x t : ℝ) :
    travelingWave profile 0 x t = profile x := by
  simp [travelingWave]

/-- With zero background velocity, the coupled system has one incoming
family at each boundary and one stationary family. -/
theorem coupledAcoustics_zeroBackground_boundaryCounts
    (soundSpeed : ℝ) (hsound : 0 < soundSpeed) :
    leftInflowCount (coupledAcousticsSpeeds 0 soundSpeed) = 1 ∧
    rightInflowCount (coupledAcousticsSpeeds 0 soundSpeed) = 1 ∧
    zeroSpeedCount (coupledAcousticsSpeeds 0 soundSpeed) = 1 := by
  classical
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  simp [leftInflowCount, rightInflowCount,
    zeroSpeedCount, coupledAcousticsSpeeds,
    huniv, Finset.filter_insert, Finset.filter_singleton,
    hsound, not_lt.mpr hsound.le, ne_of_gt hsound]


end NumStability
