/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.PistonWaveWave

/-!
# Averaging across one complete bounce period

/. A period has length `2/c` in the unit tube.
The exact time mean is the slow pressure at the center of that period and the
linear piston-to-wall velocity profile.
-/

namespace NumStability

open MeasureTheory

theorem pressure_eq_steps
    (density soundSpeed initialPressure epsilon x t : ℝ) :
    pistonWaveWavePressure density soundSpeed initialPressure epsilon x t =
      initialPressure + acousticImpedance density soundSpeed * epsilon *
        pistonWaveWaveStep (soundSpeed * t - x) +
      acousticImpedance density soundSpeed * epsilon *
        pistonWaveWaveStep (soundSpeed * t + x - 2) := by
  unfold pistonWaveWavePressure
    rightInvariant leftInvariant
  ring

theorem velocity_eq_steps
    (density soundSpeed initialPressure epsilon x t : ℝ)
    (hZ : acousticImpedance density soundSpeed ≠ 0) :
    pistonWaveWaveVelocity density soundSpeed initialPressure epsilon x t =
      epsilon * pistonWaveWaveStep (soundSpeed * t - x) -
        epsilon * pistonWaveWaveStep (soundSpeed * t + x - 2) := by
  unfold pistonWaveWaveVelocity
    rightInvariant leftInvariant
  field_simp [hZ]
  ring

theorem step_timeIntervalIntegrable
    (soundSpeed d a b : ℝ) (hspeed : 0 ≤ soundSpeed) :
    IntervalIntegrable
      (fun t => pistonWaveWaveStep (soundSpeed * t + d))
      volume a b := by
  apply Monotone.intervalIntegrable
  intro s t hst
  apply step_mono
  simpa only [add_comm d] using
    add_le_add_right (mul_le_mul_of_nonneg_left hst hspeed) d

/-- The temporal mean across one complete back-and-forth crossing. -/
noncomputable def pistonWaveAveragingTimeAverage
    (soundSpeed : ℝ) (field : ℝ → ℝ → ℝ) (x a : ℝ) : ℝ :=
  soundSpeed / 2 * ∫ t in a..a + 2 / soundSpeed, field x t

theorem velocity_timeAverage
    (density soundSpeed initialPressure epsilon x a : ℝ)
    (hspeed : 0 < soundSpeed) (hdensity : 0 < density) :
    pistonWaveAveragingTimeAverage soundSpeed
      (pistonWaveWaveVelocity density soundSpeed initialPressure epsilon)
      x a = slowVelocity epsilon x a := by
  have hZ : acousticImpedance density soundSpeed ≠ 0 :=
    (mul_pos hdensity hspeed).ne'
  have hr : IntervalIntegrable
      (fun t => pistonWaveWaveStep (soundSpeed * t - x))
      volume a (a + 2 / soundSpeed) := by
    simpa only [sub_eq_add_neg] using
      step_timeIntervalIntegrable
        soundSpeed (-x) a (a + 2 / soundSpeed) hspeed.le
  have hl : IntervalIntegrable
      (fun t => pistonWaveWaveStep (soundSpeed * t + x - 2))
      volume a (a + 2 / soundSpeed) := by
    simpa only [sub_eq_add_neg, add_assoc] using
      step_timeIntervalIntegrable
        soundSpeed (x - 2) a (a + 2 / soundSpeed) hspeed.le
  have hir :
      (∫ t in a..a + 2 / soundSpeed,
        pistonWaveWaveStep (soundSpeed * t - x)) =
        (soundSpeed * a - x + 2) / soundSpeed := by
    simpa only [sub_eq_add_neg] using
      step_timePeriodIntegral
        soundSpeed a (-x) hspeed
  have hil :
      (∫ t in a..a + 2 / soundSpeed,
        pistonWaveWaveStep (soundSpeed * t + x - 2)) =
        (soundSpeed * a + x - 2 + 2) / soundSpeed := by
    simpa only [sub_eq_add_neg, add_assoc] using
      step_timePeriodIntegral
        soundSpeed a (x - 2) hspeed
  unfold pistonWaveAveragingTimeAverage
  simp_rw [velocity_eq_steps
    density soundSpeed initialPressure epsilon x _ hZ]
  rw [intervalIntegral.integral_sub (hr.const_mul epsilon) (hl.const_mul epsilon),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hir, hil]
  change soundSpeed / 2 *
    (epsilon * ((soundSpeed * a - x + 2) / soundSpeed) -
      epsilon * ((soundSpeed * a + x - 2 + 2) / soundSpeed)) =
      slowVelocity epsilon x a
  dsimp [slowVelocity]
  field_simp [hspeed.ne']
  ring

theorem pressure_timeAverage
    (bulkModulus density soundSpeed initialPressure epsilon x a : ℝ)
    (hspeed : 0 < soundSpeed)
    (hmaterial : bulkModulus = density * soundSpeed ^ 2) :
    pistonWaveAveragingTimeAverage soundSpeed
      (pistonWaveWavePressure density soundSpeed initialPressure epsilon)
      x a =
        slowPressure bulkModulus initialPressure epsilon
          x (a + 1 / soundSpeed) := by
  let coeff := acousticImpedance density soundSpeed * epsilon
  have hr : IntervalIntegrable
      (fun t => pistonWaveWaveStep (soundSpeed * t - x))
      volume a (a + 2 / soundSpeed) := by
    simpa only [sub_eq_add_neg] using
      step_timeIntervalIntegrable
        soundSpeed (-x) a (a + 2 / soundSpeed) hspeed.le
  have hl : IntervalIntegrable
      (fun t => pistonWaveWaveStep (soundSpeed * t + x - 2))
      volume a (a + 2 / soundSpeed) := by
    simpa only [sub_eq_add_neg, add_assoc] using
      step_timeIntervalIntegrable
        soundSpeed (x - 2) a (a + 2 / soundSpeed) hspeed.le
  have hir :
      (∫ t in a..a + 2 / soundSpeed,
        pistonWaveWaveStep (soundSpeed * t - x)) =
        (soundSpeed * a - x + 2) / soundSpeed := by
    simpa only [sub_eq_add_neg] using
      step_timePeriodIntegral
        soundSpeed a (-x) hspeed
  have hil :
      (∫ t in a..a + 2 / soundSpeed,
        pistonWaveWaveStep (soundSpeed * t + x - 2)) =
        (soundSpeed * a + x - 2 + 2) / soundSpeed := by
    simpa only [sub_eq_add_neg, add_assoc] using
      step_timePeriodIntegral
        soundSpeed a (x - 2) hspeed
  have hconst : IntervalIntegrable (fun _ : ℝ => initialPressure)
      volume a (a + 2 / soundSpeed) := intervalIntegrable_const
  unfold pistonWaveAveragingTimeAverage
  simp_rw [pressure_eq_steps
    density soundSpeed initialPressure epsilon x]
  rw [intervalIntegral.integral_add (hconst.add (hr.const_mul coeff))
      (hl.const_mul coeff),
    intervalIntegral.integral_add hconst (hr.const_mul coeff),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    hir, hil]
  simp only [intervalIntegral.integral_const]
  dsimp [slowPressure, coeff, acousticImpedance]
  field_simp [hspeed.ne']
  rw [hmaterial]
  ring

/-- Averaging the exact bouncing wave over any complete round trip recovers
both macroscopic fields at the center time of the averaging interval. -/
theorem fullAverage
    (bulkModulus density soundSpeed initialPressure epsilon x a : ℝ)
    (hdensity : 0 < density) (hspeed : 0 < soundSpeed)
    (hmaterial : bulkModulus = density * soundSpeed ^ 2) :
    pistonWaveAveragingTimeAverage soundSpeed
        (pistonWaveWavePressure density soundSpeed initialPressure epsilon)
        x a =
      slowPressure bulkModulus initialPressure epsilon
        x (a + 1 / soundSpeed) ∧
    pistonWaveAveragingTimeAverage soundSpeed
        (pistonWaveWaveVelocity density soundSpeed initialPressure epsilon)
        x a =
      slowVelocity epsilon x a := by
  exact ⟨pressure_timeAverage bulkModulus density soundSpeed
    initialPressure epsilon x a hspeed hmaterial,
    velocity_timeAverage density soundSpeed
      initialPressure epsilon x a hspeed hdensity⟩


end NumStability
