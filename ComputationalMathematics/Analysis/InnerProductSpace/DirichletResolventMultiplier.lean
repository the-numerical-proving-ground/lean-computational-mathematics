import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The literal scalar multiplier for a positive resolvent step

For h>0 on the actual unit spectral interval, the
denominator h+(1-h)r is bounded below by min(h,1). The resulting actual
rational function takes values in [0,1], is continuous on that interval,
fixes one and satisfies its literal denominator identity. No operator
identification, Euler convergence or Markov property is assumed or asserted.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace NumStability.Analysis.InnerProductSpace.DirichletResolventMultiplier

/-- The literal rational function; all spectral uses below are on [0,1]. -/
def resolventMultiplier (h r : ℝ) : ℝ := r / (h + (1 - h) * r)

/-- The actual denominator lies above the smaller endpoint value. -/
theorem denominator_ge_min (h r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    min h 1 ≤ h + (1 - h) * r := by
  rcases le_total h 1 with hle | hge
  · rw [min_eq_left hle]
    have hp : 0 ≤ (1 - h) * r := mul_nonneg (sub_nonneg.mpr hle) hr.1
    nlinarith
  · rw [min_eq_right hge]
    have hp : 0 ≤ (h - 1) * (1 - r) :=
      mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hr.2)
    nlinarith

/-- A positive step gives a genuinely nonzero denominator throughout [0,1]. -/
theorem denominator_pos {h r : ℝ} (hh : 0 < h) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < h + (1 - h) * r := by
  have hm : 0 < min h 1 := lt_min hh zero_lt_one
  exact hm.trans_le (denominator_ge_min h r hr)

/-- The actual zero spectral value stays zero, without a division convention premise. -/
theorem resolventMultiplier_zero (h : ℝ) : resolventMultiplier h 0 = 0 := by
  simp only [resolventMultiplier, mul_zero, add_zero, zero_div]

/-- The actual unit spectral value is fixed for every real step parameter. -/
theorem resolventMultiplier_one (h : ℝ) : resolventMultiplier h 1 = 1 := by
  have hd : h + (1 - h) * 1 = 1 := by ring
  simp only [resolventMultiplier, hd, div_one]

/-- The literal positive-step multiplier takes the whole unit interval into itself. -/
theorem resolventMultiplier_mem_Icc {h r : ℝ} (hh : 0 < h)
    (hr : r ∈ Icc (0 : ℝ) 1) : resolventMultiplier h r ∈ Icc (0 : ℝ) 1 := by
  have hd := denominator_pos hh hr
  constructor
  · exact div_nonneg hr.1 hd.le
  · change r / (h + (1 - h) * r) ≤ 1
    apply (div_le_iff₀ hd).2
    have hp : 0 ≤ h * (1 - r) := mul_nonneg hh.le (sub_nonneg.mpr hr.2)
    nlinarith

/-- The actual quotient satisfies its defining multiplication identity on the spectrum. -/
theorem resolventMultiplier_mul_denominator {h r : ℝ} (hh : 0 < h)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    resolventMultiplier h r * (h + (1 - h) * r) = r := by
  exact div_mul_cancel₀ r (denominator_pos hh hr).ne'

/-- Genuine continuity on the full closed unit spectral interval. -/
theorem continuousOn_resolventMultiplier {h : ℝ} (hh : 0 < h) :
    ContinuousOn (resolventMultiplier h) (Icc (0 : ℝ) 1) := by
  change ContinuousOn (fun r : ℝ => r / (h + (1 - h) * r)) (Icc (0 : ℝ) 1)
  apply continuousOn_id.div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  intro r hr
  exact (denominator_pos hh hr).ne'


end NumStability.Analysis.InnerProductSpace.DirichletResolventMultiplier
