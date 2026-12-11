import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Optimal real Lipschitz constants of continuous linear maps

The operator norm is the attained least nonnegative real Lipschitz constant,
including when the domain or codomain is trivial.
-/
noncomputable section
namespace NumStability.HDP.Metric.LipschitzConstants

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator norm supplies a real global Lipschitz bound. -/
theorem clm_norm_mem_realAdmissible (T : E →L[ℝ] F) :
    ‖T‖ ∈ realAdmissible (T : E → F) := by
  intro x y
  simpa only [dist_eq_norm, map_sub] using T.le_opNorm (x - y)

/-- The least nonnegative real Lipschitz bound equals the operator norm. -/
theorem clm_isLeast_nonnegativeAdmissible (T : E →L[ℝ] F) :
    IsLeast (nonnegativeAdmissible (T : E → F)) ‖T‖ := by
  refine ⟨⟨norm_nonneg T, clm_norm_mem_realAdmissible T⟩, ?_⟩
  intro L hL
  apply T.opNorm_le_bound hL.1
  intro x
  simpa only [dist_eq_norm, map_zero, sub_zero] using hL.2 x 0

/-- The actual real infimum of nonnegative Lipschitz bounds is the operator norm. -/
theorem clm_sInf_nonnegativeAdmissible (T : E →L[ℝ] F) :
    sInf (nonnegativeAdmissible (T : E → F)) = ‖T‖ :=
  (clm_isLeast_nonnegativeAdmissible T).csInf_eq

end NumStability.HDP.Metric.LipschitzConstants
