import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar exponential optimizer

An elementary logarithmic inequality supplies an interpolation parameter on the unit interval.
-/

namespace NumStability.HDP.Probability.ConvexDistance.ScalarOptimization

noncomputable section

open Set

private def scalarAux (s : ℝ) : ℝ :=
  Real.log (2 - s) + (2 * s - 1) * Real.log s - (1 - s) ^ 2

private def scalarAuxDeriv (s : ℝ) : ℝ :=
  2 * Real.log s + 4 - 2 * s - s⁻¹ - (2 - s)⁻¹

private theorem hasDerivAt_scalarAux {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    HasDerivAt scalarAux (scalarAuxDeriv s) s := by
  have h2s : 0 < 2 - s := sub_pos.mpr hs2
  have hleft := ((hasDerivAt_id s).const_sub 2).log h2s.ne'
  have hlin := ((hasDerivAt_id s).const_mul 2).sub_const 1
  have hquad := ((hasDerivAt_id s).const_sub 1).pow 2
  unfold scalarAux scalarAuxDeriv
  convert (hleft.add (hlin.mul (Real.hasDerivAt_log hs.ne'))).sub hquad using 1
  · rfl
  norm_num [div_eq_mul_inv]
  nlinarith [mul_inv_cancel₀ hs.ne']

private theorem scalarAuxDeriv_nonpos {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    scalarAuxDeriv s ≤ 0 := by
  have h2s : 0 < 2 - s := sub_pos.mpr hs2
  have hprodpos : 0 < s * (2 - s) := mul_pos hs h2s
  have hinv : s⁻¹ + (2 - s)⁻¹ = 2 / (s * (2 - s)) := by
    field_simp [hs.ne', h2s.ne']
    ring
  have hsum : (2 : ℝ) ≤ s⁻¹ + (2 - s)⁻¹ := by
    rw [hinv]
    apply (le_div_iff₀ hprodpos).2
    nlinarith [sq_nonneg (s - 1)]
  have hlog := Real.log_le_sub_one_of_pos hs
  unfold scalarAuxDeriv
  linarith

private theorem scalarAux_antitoneOn : AntitoneOn scalarAux (Ioo (0 : ℝ) 2) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := scalarAuxDeriv) (convex_Ioo (0 : ℝ) 2) ?_ ?_ ?_
  · intro s hs
    exact (hasDerivAt_scalarAux hs.1 hs.2).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : s ∈ Ioo (0 : ℝ) 2 := interior_subset hs
    exact (hasDerivAt_scalarAux hs'.1 hs'.2).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Ioo (0 : ℝ) 2 := interior_subset hs
    exact scalarAuxDeriv_nonpos hs'.1 hs'.2

private theorem exp_one_quarter_le_four_thirds :
    Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have hsmall := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  have hrel : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
    rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    rw [hrel]
    linarith
  calc
    Real.exp (1 / 4 : ℝ) ≤ Real.exp (Real.log (4 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr hlog
    _ = 4 / 3 := Real.exp_log (by norm_num)

theorem exists_scalar_optimizer (q : ℝ) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      Real.exp ((1 - a) ^ 2 / 4 - a * Real.log q) ≤ 2 - q := by
  by_cases hhalf : q ≤ 1 / 2
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    have hfinal := exp_one_quarter_le_four_thirds.trans
      (show (4 / 3 : ℝ) ≤ 2 - q by linarith)
    simpa only [sub_zero, zero_mul, one_pow] using hfinal
  · have hqpos : 0 < q := by linarith
    have hq2 : q < 2 := by linarith
    have haux : 0 ≤ scalarAux q := by
      have h := scalarAux_antitoneOn
        (show q ∈ Ioo (0 : ℝ) 2 from ⟨hqpos, hq2⟩)
        (show (1 : ℝ) ∈ Ioo (0 : ℝ) 2 by constructor <;> norm_num)
        hq1
      have hzero : scalarAux (1 : ℝ) = 0 := by
        unfold scalarAux
        rw [show (2 - (1 : ℝ)) = 1 by norm_num, Real.log_one]
        ring
      rw [hzero] at h
      exact h
    refine ⟨2 * q - 1, by linarith, by linarith, ?_⟩
    have hexponent : (1 - (2 * q - 1)) ^ 2 / 4 -
        (2 * q - 1) * Real.log q ≤ Real.log (2 - q) := by
      unfold scalarAux at haux
      nlinarith
    calc
      Real.exp ((1 - (2 * q - 1)) ^ 2 / 4 - (2 * q - 1) * Real.log q) ≤
          Real.exp (Real.log (2 - q)) := Real.exp_le_exp.mpr hexponent
      _ = 2 - q := Real.exp_log (by linarith)

end

end NumStability.HDP.Probability.ConvexDistance.ScalarOptimization
