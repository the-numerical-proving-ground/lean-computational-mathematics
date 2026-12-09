/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionGodunovFlux
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionForwardRectangle

/-!
# Actual Godunov flux averages and terminal cell means under full-step CFL

Actual original-face physical flux agrees with the original Godunov flux on
0<t<T. The two time endpoints are null for integration, so terminal Courant-one
contact is retained. Actual full forward rectangle conservation and actual
initial cell masses then identify terminal cell means with the existing finite
grid Godunov update, including both supplied boundary fluxes. The same global
evolution is used throughout; stationary fixed-face shocks stay in its flux.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Interval

namespace NumStability

private theorem interface_flux_eq_gridFlux {N : ℕ} (old : Fin (N + 2) → ℝ) (j : Fin (N + 1)) :
    burgersSelectedInterfaceState (burgersActionState old j.val)
        (burgersActionState old (j.val + 1)) ^ 2 / 2 = burgersFiniteGridFlux old j := by
  have hL : burgersActionState old j.val = old j.castSucc := burgersActionState_eq old j.castSucc
  have hR : burgersActionState old (j.val + 1) = old j.succ := burgersActionState_eq old j.succ
  unfold burgersFiniteGridFlux burgersPhysicalInterfaceFlux
  rw [hL, hR]

theorem burgersFiniteActionEvolution_CFL_face_flux_integral {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width horizon bound : ℝ) (j : Fin (N + 1))
    (hwidth : 0 < width) (horizon_pos : 0 < horizon)
    (hprop : burgersFiniteActionPropagationBound old origin width horizon bound)
    (hCFL : bound * horizon ≤ width) :
    IntervalIntegrable (fun time => burgersFiniteActionEvolution old origin width
        (burgersActionFace origin width j.val) time ^ 2 / 2) volume 0 horizon ∧
      (∫ time in (0 : ℝ)..horizon, burgersFiniteActionEvolution old origin width
        (burgersActionFace origin width j.val) time ^ 2 / 2) =
          horizon * burgersFiniteGridFlux old j := by
  have hi := (burgersFiniteActionEvolution_temporal_flux_integral old origin width
    (burgersActionFace origin width j.val) 0 horizon hwidth.le (le_refl 0) horizon_pos.le).1
  have heq : ∀ᵐ time : ℝ, time ∈ Ι (0 : ℝ) horizon →
      burgersFiniteActionEvolution old origin width
          (burgersActionFace origin width j.val) time ^ 2 / 2 = burgersFiniteGridFlux old j := by
    filter_upwards [volume.ae_ne horizon] with time hne ht
    rw [uIoc_of_le horizon_pos.le] at ht
    exact (burgersFiniteActionEvolution_CFL_face_flux
      old origin width horizon bound time j hwidth hprop hCFL
        ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩).trans (interface_flux_eq_gridFlux old j)
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ _time in (0 : ℝ)..horizon, burgersFiniteGridFlux old j :=
      intervalIntegral.integral_congr_ae heq
    _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The result uses the physical time average of the SAME global field,
including terminal Courant-one contact and either supplied ghost. -/
theorem burgersFiniteActionEvolution_CFL_face_timeAverage {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width horizon bound : ℝ) (j : Fin (N + 1))
    (hwidth : 0 < width) (horizon_pos : 0 < horizon)
    (hprop : burgersFiniteActionPropagationBound old origin width horizon bound)
    (hCFL : bound * horizon ≤ width) :
    (∫ time in (0 : ℝ)..horizon, burgersFiniteActionEvolution old origin width
        (burgersActionFace origin width j.val) time ^ 2 / 2) / horizon =
      burgersFiniteGridFlux old j := by
  rw [(burgersFiniteActionEvolution_CFL_face_flux_integral
    old origin width horizon bound j hwidth horizon_pos hprop hCFL).2]
  field_simp [horizon_pos.ne']

private theorem cell_face_width {N : ℕ} (origin width : ℝ) (cell : Fin N) :
    burgersActionFace origin width cell.succ.val -
      burgersActionFace origin width cell.castSucc.val = width := by
  simp only [burgersActionFace_eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private theorem initial_cell_mass {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width : ℝ) (cell : Fin N) (hwidth : 0 < width) :
    (∫ x in burgersActionFace origin width cell.castSucc.val..
      burgersActionFace origin width cell.succ.val,
        burgersFiniteActionEvolution old origin width x 0) = old cell.castSucc.succ * width := by
  have hleft := (burgersActionFace_mem_adjacent_segments origin width cell.castSucc hwidth).2
  have hright := (burgersActionFace_mem_adjacent_segments origin width cell.succ hwidth).1
  have hp := burgersInitialPrimitive_sub_on_segment old origin width cell.castSucc.succ
    (burgersActionFace origin width cell.succ.val)
    (burgersActionFace origin width cell.castSucc.val) hright hleft
  have hi := (burgersFiniteActionEvolution_spatial_integral old origin width 0
    (burgersActionFace origin width cell.castSucc.val)
    (burgersActionFace origin width cell.succ.val) hwidth.le (le_refl 0)).2
  rw [burgersFiniteActionForwardPotential_initial,
    burgersFiniteActionForwardPotential_initial, hp, cell_face_width] at hi
  exact hi

/-- The terminal means are exactly the existing conservative Godunov step.
Nondegenerate cell geometry and actual spatial integrability are included. -/
theorem burgersFiniteActionEvolution_CFL_cell_average {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width horizon bound : ℝ) (cell : Fin N)
    (hwidth : 0 < width) (horizon_pos : 0 < horizon)
    (hprop : burgersFiniteActionPropagationBound old origin width horizon bound)
    (hCFL : bound * horizon ≤ width) :
    IsOneDimensionalCellAverage
      (fun x => burgersFiniteActionEvolution old origin width x horizon)
      (burgersActionFace origin width cell.castSucc.val)
      (burgersActionFace origin width cell.succ.val)
      (burgersFiniteGridStep horizon width old cell) := by
  let L := burgersActionFace origin width cell.castSucc.val
  let R := burgersActionFace origin width cell.succ.val
  have hgap : R - L = width := cell_face_width origin width cell
  have horder : L < R := by linarith
  have hrect := burgersFiniteActionEvolution_forwardRectangle
    old origin width L R 0 horizon hwidth.le (le_refl 0) horizon_pos.le
  have hL := burgersFiniteActionEvolution_CFL_face_flux_integral
    old origin width horizon bound cell.castSucc hwidth horizon_pos hprop hCFL
  have hR := burgersFiniteActionEvolution_CFL_face_flux_integral
    old origin width horizon bound cell.succ hwidth horizon_pos hprop hCFL
  have hmass := initial_cell_mass old origin width cell hwidth
  have hbalance := hrect.2.2.2.2
  rw [intervalIntegral.integral_sub hL.1 hR.1, hL.2, hR.2, hmass] at hbalance
  have hfinal : (∫ x in L..R, burgersFiniteActionEvolution old origin width x horizon) =
      old cell.castSucc.succ * width + horizon *
        (burgersFiniteGridFlux old cell.castSucc - burgersFiniteGridFlux old cell.succ) := by
    linarith [hbalance]
  refine ⟨horder, hrect.2.1, ?_⟩
  unfold burgersFiniteGridStep finiteVolumeCellAverageUpdate oneDimensionalCellAverage
  rw [hgap, hfinal]
  simp only [smul_eq_mul]
  field_simp [hwidth.ne']
  ring

end NumStability
