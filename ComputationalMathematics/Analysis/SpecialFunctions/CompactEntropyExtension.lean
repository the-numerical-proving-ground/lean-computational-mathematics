import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual compact smooth entropy extensions on positive closed intervals

Two literal smooth transitions produce a
cutoff that is one on an OPEN interval containing [a,b] when 0<a<=b, including
a=b. Multiplying x log x by this cutoff gives a genuinely globally smooth
compact function, with support bounded away from zero. Its value and derivative
agree with x log x and 1+log x on the whole closed interval. It and its derivative
vanish at zero. Compact support of the actual second derivative supplies a
global bound, and the genuine mean-value theorem makes the actual first
derivative globally Lipschitz. No extension, derivative bound or entropy-flow
profile is supplied.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff NNReal

namespace NumStability.Analysis.SpecialFunctions.CompactEntropyExtension

private def cutoff (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a / 2) / (a / 4)) *
    Real.smoothTransition ((b + a / 2 - x) / (a / 4))

/-- The literal compact entropy extension, on the original real norm. -/
def entropyExtension (a b x : ℝ) : ℝ := cutoff a b x * (x * Real.log x)

private theorem cutoff_contDiff (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) := by
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (a / 4))).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).div_const (a / 4)))

private theorem cutoff_eq_one {a b x : ℝ} (ha : 0 < a)
    (hx : 3 * a / 4 ≤ x) (hy : x ≤ b + a / 4) : cutoff a b x = 1 := by
  have hd : 0 < a / 4 := by linarith
  have hl : 1 ≤ (x - a / 2) / (a / 4) := by
    apply (le_div_iff₀ hd).mpr
    linarith
  have hr : 1 ≤ (b + a / 2 - x) / (a / 4) := by
    apply (le_div_iff₀ hd).mpr
    linarith
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le hl, Real.smoothTransition.one_of_one_le hr, one_mul]

private theorem extension_zero_of_le {a b x : ℝ} (ha : 0 < a) (hx : x ≤ a / 2) :
    entropyExtension a b x = 0 := by
  have hd : 0 ≤ a / 4 := by linarith
  have hl : (x - a / 2) / (a / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd
  unfold entropyExtension cutoff
  rw [Real.smoothTransition.zero_of_nonpos hl, zero_mul, zero_mul]

private theorem extension_zero_of_ge {a b x : ℝ} (ha : 0 < a) (hx : b + a / 2 ≤ x) :
    entropyExtension a b x = 0 := by
  have hd : 0 ≤ a / 4 := by linarith
  have hr : (b + a / 2 - x) / (a / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd
  unfold entropyExtension cutoff
  rw [Real.smoothTransition.zero_of_nonpos hr, mul_zero, zero_mul]

/-- Genuine smoothness uses the logarithm only at positive points and a true zero germ elsewhere. -/
theorem entropyExtension_contDiff {a b : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (entropyExtension a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · exact (cutoff_contDiff a b).contDiffAt.mul
      (contDiffAt_id.mul (Real.contDiffAt_log.mpr hx.ne'))
  · have hxa : x < a / 2 := by linarith
    have he : entropyExtension a b =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
      filter_upwards [eventually_lt_nhds hxa] with y hy
      exact extension_zero_of_le ha hy.le
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- The actual topological support lies in an explicit compact interval away from zero. -/
theorem entropyExtension_tsupport_subset {a b : ℝ} (ha : 0 < a) :
    tsupport (entropyExtension a b) ⊆ Icc (a / 2) (b + a / 2) := by
  change closure (Function.support (entropyExtension a b)) ⊆ _
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · by_contra h
    exact hx (extension_zero_of_le ha (le_of_lt (lt_of_not_ge h)))
  · by_contra h
    exact hx (extension_zero_of_ge ha (le_of_lt (lt_of_not_ge h)))

/-- The extension has actual compact support, not an assumed support profile. -/
theorem entropyExtension_hasCompactSupport {a b : ℝ} (ha : 0 < a) :
    HasCompactSupport (entropyExtension a b) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport (entropyExtension a b))
    (entropyExtension_tsupport_subset ha)

/-- The actual extension agrees with x log x on the ENTIRE closed positive interval. -/
theorem entropyExtension_eq_mul_log {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    entropyExtension a b x = x * Real.log x := by
  have hl : 3 * a / 4 ≤ x := by linarith [hx.1]
  have hr : x ≤ b + a / 4 := by linarith [hx.2]
  unfold entropyExtension
  rw [cutoff_eq_one ha hl hr, one_mul]

private theorem extension_eventually_eq_mul_log {a b x : ℝ} (ha : 0 < a)
    (hx : x ∈ Icc a b) :
    entropyExtension a b =ᶠ[𝓝 x] fun y : ℝ => y * Real.log y := by
  have hl : 3 * a / 4 < x := by linarith [hx.1]
  have hr : x < b + a / 4 := by linarith [hx.2]
  filter_upwards [Ioo_mem_nhds hl hr] with y hy
  unfold entropyExtension
  rw [cutoff_eq_one ha hy.1.le hy.2.le, one_mul]

/-- The actual derivative formula holds at both endpoints, including the singleton interval. -/
theorem deriv_entropyExtension_eq {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    deriv (entropyExtension a b) x = 1 + Real.log x := by
  have hxp : 0 < x := ha.trans_le hx.1
  have hd : HasDerivAt (fun y : ℝ => y * Real.log y) (1 + Real.log x) x := by
    apply ((hasDerivAt_id x).mul (Real.hasDerivAt_log hxp.ne')).congr_deriv
    change 1 * Real.log x + x * x⁻¹ = 1 + Real.log x
    rw [mul_inv_cancel₀ hxp.ne']
    ring
  exact (hd.congr_of_eventuallyEq (extension_eventually_eq_mul_log ha hx)).deriv

/-- The genuine zero germ gives BOTH normalizations required by the integral-Taylor producer. -/
theorem entropyExtension_zero_and_deriv_zero {a b : ℝ} (ha : 0 < a) :
    entropyExtension a b 0 = 0 ∧ deriv (entropyExtension a b) 0 = 0 := by
  refine ⟨extension_zero_of_le ha (by linarith), ?_⟩
  have hp : (0 : ℝ) < a / 2 := by linarith
  have he : entropyExtension a b =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => 0 := by
    filter_upwards [eventually_lt_nhds hp] with x hx
    exact extension_zero_of_le ha hx.le
  exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he).deriv

/-- Compact smoothness bounds the actual second derivative; genuine mean value gives global Lipschitz. -/
theorem exists_lipschitz_deriv_entropyExtension {a b : ℝ} (ha : 0 < a) :
    ∃ L : ℝ≥0, LipschitzWith L (deriv (entropyExtension a b)) := by
  have hψ : ContDiff ℝ ∞ (entropyExtension a b) := entropyExtension_contDiff ha
  have hd : ContDiff ℝ ∞ (deriv (entropyExtension a b)) :=
    (contDiff_infty_iff_deriv.mp hψ).2
  have hcompact : HasCompactSupport (deriv (deriv (entropyExtension a b))) :=
    (entropyExtension_hasCompactSupport ha).deriv.deriv
  have hcont : Continuous (deriv (deriv (entropyExtension a b))) :=
    hd.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hcont
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨L, lipschitzWith_of_nnNorm_deriv_le (hd.differentiable (by simp)) ?_⟩
  intro x
  change ‖deriv (deriv (entropyExtension a b)) x‖ ≤ max C 0
  exact (hC x).trans (le_max_left _ _)

end NumStability.Analysis.SpecialFunctions.CompactEntropyExtension
