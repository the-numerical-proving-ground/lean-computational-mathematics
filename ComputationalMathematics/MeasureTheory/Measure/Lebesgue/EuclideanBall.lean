import ComputationalMathematics.MeasureTheory.Measure.MinkowskiContent.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Euclidean closed-ball mass and equal-volume witnesses

Actual finite Haar ball masses are positive, strictly increasing on positive radii in positive dimension, and continuous under radius limits. Every nonzero finite outer volume has a positive-radius ball witness, without set measurability. The polynomial calibration is reused from MinkowskiContent.Basic.
-/

noncomputable section

namespace NumStability.MeasureTheory.EuclideanBall
open _root_.MeasureTheory Metric Set Filter
open scoped Topology ENNReal

/-- The Lebesgue volume of the closed ball of radius `r` centred at the origin of `ℝⁿ`. -/
noncomputable def closedBallVolume (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)

theorem closedBallVolume_unit_toReal_pos (n : ℕ) : 0 < (NumStability.MeasureTheory.EuclideanBall.closedBallVolume n 1).toReal := by
  exact ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin n)) (by norm_num)).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_ne_top

theorem closedBallVolume_strictMono_positive {n : ℕ} (hn : 1 ≤ n)
    {s r : ℝ} (hs : 0 < s) (hsr : s < r) : NumStability.MeasureTheory.EuclideanBall.closedBallVolume n s < NumStability.MeasureTheory.EuclideanBall.closedBallVolume n r := by
  change volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) s) <
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
  rw [NumStability.MeasureTheory.MinkowskiContent.volume_closedBall_eq_ofReal_polynomial n 0 hs.le,
    NumStability.MeasureTheory.MinkowskiContent.volume_closedBall_eq_ofReal_polynomial n 0 (hs.trans hsr).le]
  apply (ENNReal.ofReal_lt_ofReal_iff
    (mul_pos (pow_pos (hs.trans hsr) _) (NumStability.MeasureTheory.EuclideanBall.closedBallVolume_unit_toReal_pos n))).2
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hsr hs.le (by omega))
    (NumStability.MeasureTheory.EuclideanBall.closedBallVolume_unit_toReal_pos n)

/-- Only ball volumes are passed to the limit, not measures of arbitrary level sets. -/
theorem tendsto_closedBallVolume {n : ℕ} {f : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : Tendsto f atTop (𝓝 r)) :
    Tendsto (fun j => NumStability.MeasureTheory.EuclideanBall.closedBallVolume n (f j)) atTop (𝓝 (NumStability.MeasureTheory.EuclideanBall.closedBallVolume n r)) := by
  have he : ∀ᶠ j in atTop, 0 < f j := hf.eventually (Ioi_mem_nhds hr)
  have hp := ENNReal.tendsto_ofReal ((hf.pow n).mul_const ((NumStability.MeasureTheory.EuclideanBall.closedBallVolume n 1).toReal))
  rw [show NumStability.MeasureTheory.EuclideanBall.closedBallVolume n r = ENNReal.ofReal
    (r ^ n * (NumStability.MeasureTheory.EuclideanBall.closedBallVolume n 1).toReal) from NumStability.MeasureTheory.MinkowskiContent.volume_closedBall_eq_ofReal_polynomial n 0 hr.le]
  exact hp.congr' (he.mono fun j hj => (NumStability.MeasureTheory.MinkowskiContent.volume_closedBall_eq_ofReal_polynomial n 0 hj.le).symm)

theorem exists_positive_radius_equal_outer_volume {n : ℕ} (hn : 1 ≤ n)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hzero : volume A ≠ 0) (hfinite : volume A ≠ ∞) :
    ∃ r : ℝ, 0 < r ∧ volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = volume A := by
  let V : ℝ≥0∞ := volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hVfinite : V ≠ ∞ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_ne_top
  have hVpos : 0 < V.toReal := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin n)) (by norm_num)).ne' hVfinite
  have hApos : 0 < (volume A).toReal := ENNReal.toReal_pos hzero hfinite
  let r : ℝ := ((volume A).toReal / V.toReal) ^ ((n : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hApos hVpos) _
  have hpow : r ^ n = (volume A).toReal / V.toReal :=
    Real.rpow_inv_natCast_pow (div_pos hApos hVpos).le (by omega)
  refine ⟨r, hr, ?_⟩
  rw [MeasureTheory.Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin n)) hr.le]
  simp only [finrank_euclideanSpace_fin]
  change ENNReal.ofReal (r ^ n) * V = volume A
  rw [hpow]
  calc
    _ = ENNReal.ofReal ((volume A).toReal / V.toReal) * ENNReal.ofReal V.toReal := by
      rw [ENNReal.ofReal_toReal hVfinite]
    _ = ENNReal.ofReal ((volume A).toReal / V.toReal * V.toReal) :=
      (ENNReal.ofReal_mul (le_of_lt (div_pos hApos hVpos))).symm
    _ = volume A := by
      rw [div_mul_cancel₀ _ hVpos.ne', ENNReal.ofReal_toReal hfinite]

end NumStability.MeasureTheory.EuclideanBall
