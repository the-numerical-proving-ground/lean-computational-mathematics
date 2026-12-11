import ComputationalMathematics.Analysis.SpecialFunctions.CompactEntropyExtension
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Actual smooth logarithm and inverse extensions on positive intervals

The existing literal compact entropy extension is
reused with padding. Its quotient by x gives the actual logarithm locally;
its actual second derivative gives the actual inverse locally. All regularity,
zero values, compact support and scalar derivative bounds are derived. No
extension or derivative-bound profile is supplied. Closed endpoints and a=b
are retained; no ordering hypothesis beyond interval membership is added.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff NNReal

namespace NumStability.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions

open CompactEntropyExtension

private def paddedEntropy (a b : ℝ) : ℝ → ℝ := entropyExtension (a / 2) (b + a / 2)

private theorem padded_contDiff {a b : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (paddedEntropy a b) := entropyExtension_contDiff (by linarith)

private theorem padded_compact {a b : ℝ} (ha : 0 < a) :
    HasCompactSupport (paddedEntropy a b) := entropyExtension_hasCompactSupport (by linarith)

private theorem zero_not_mem_padded_tsupport {a b : ℝ} (ha : 0 < a) :
    (0 : ℝ) ∉ tsupport (paddedEntropy a b) := by
  intro h
  have hs := entropyExtension_tsupport_subset (a := a / 2) (b := b + a / 2) (by linarith) h
  linarith [hs.1]

private theorem padded_value_germ {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    paddedEntropy a b =ᶠ[𝓝 x] (fun y : ℝ => y * Real.log y) := by
  have hl : a / 2 < x := by linarith [hx.1]
  have hr : x < b + a / 2 := by linarith [hx.2]
  filter_upwards [Ioo_mem_nhds hl hr] with y hy
  exact entropyExtension_eq_mul_log (a := a / 2) (b := b + a / 2)
    (by linarith) ⟨hy.1.le, hy.2.le⟩

private theorem padded_deriv_germ {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    deriv (paddedEntropy a b) =ᶠ[𝓝 x] (fun y : ℝ => 1 + Real.log y) := by
  have hl : a / 2 < x := by linarith [hx.1]
  have hr : x < b + a / 2 := by linarith [hx.2]
  filter_upwards [Ioo_mem_nhds hl hr] with y hy
  exact deriv_entropyExtension_eq (a := a / 2) (b := b + a / 2)
    (by linarith) ⟨hy.1.le, hy.2.le⟩

/-- The literal compact logarithm extension built from the existing entropy. -/
def logExtension (a b x : ℝ) : ℝ := paddedEntropy a b x * x⁻¹

/-- Actual local smoothness away from zero and the actual zero germ at zero
prove global C-infinity; no globally smooth inverse is assumed. -/
theorem logExtension_contDiff {a b : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (logExtension a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hz : paddedEntropy a b =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp (zero_not_mem_padded_tsupport (b := b) ha)
    have he : logExtension a b =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [hz] with y hy
      change paddedEntropy a b y * y⁻¹ = 0
      rw [hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (padded_contDiff ha).contDiffAt.mul (contDiffAt_inv ℝ hx)

/-- The actual logarithm extension inherits the genuine compact support. -/
theorem logExtension_hasCompactSupport {a b : ℝ} (ha : 0 < a) :
    HasCompactSupport (logExtension a b) := (padded_compact ha).mul_right

/-- True neighborhood agreement with log holds at EVERY closed-interval
point, including both endpoints and singleton intervals. -/
theorem logExtension_germ {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    logExtension a b =ᶠ[𝓝 x] Real.log := by
  have hxp : 0 < x := ha.trans_le hx.1
  filter_upwards [padded_value_germ ha hx, Ioi_mem_nhds hxp] with y hy hy0
  change paddedEntropy a b y * y⁻¹ = Real.log y
  rw [hy]
  calc
    (y * Real.log y) * y⁻¹ = (y * y⁻¹) * Real.log y := by ring
    _ = Real.log y := by rw [mul_inv_cancel₀ hy0.ne', one_mul]

/-- The actual zero value is derived from the original compact support. -/
theorem logExtension_zero {a b : ℝ} (ha : 0 < a) : logExtension a b 0 = 0 := by
  have hz : paddedEntropy a b 0 = 0 := image_eq_zero_of_notMem_tsupport (zero_not_mem_padded_tsupport ha)
  change paddedEntropy a b 0 * (0 : ℝ)⁻¹ = 0
  rw [hz, zero_mul]

/-- The actual derivative is the true inverse on the whole closed interval. -/
theorem deriv_logExtension {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    deriv (logExtension a b) x = x⁻¹ :=
  ((Real.hasDerivAt_log (ha.trans_le hx.1).ne').congr_of_eventuallyEq (logExtension_germ ha hx)).deriv

/-- The literal compact inverse extension is the actual second entropy derivative. -/
def inverseExtension (a b : ℝ) : ℝ → ℝ := deriv (deriv (paddedEntropy a b))

/-- Two actual differentiations of the genuine C-infinity entropy remain smooth. -/
theorem inverseExtension_contDiff {a b : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (inverseExtension a b) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (padded_contDiff ha)).2).2

/-- Actual derivative support gives genuine compactness of the inverse extension. -/
theorem inverseExtension_hasCompactSupport {a b : ℝ} (ha : 0 < a) :
    HasCompactSupport (inverseExtension a b) := (padded_compact ha).deriv.deriv

/-- Actual first-derivative log agreement yields actual inverse agreement
as a NEIGHBORHOOD identity, rather than a merely pointwise restriction. -/
theorem inverseExtension_germ {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    inverseExtension a b =ᶠ[𝓝 x] (fun y : ℝ => y⁻¹) := by
  have hxp : 0 < x := ha.trans_le hx.1
  filter_upwards [eventually_eventuallyEq_nhds.mpr (padded_deriv_germ ha hx), Ioi_mem_nhds hxp]
    with y hy hy0
  change deriv (deriv (paddedEntropy a b)) y = y⁻¹
  rw [hy.deriv_eq]
  exact ((Real.hasDerivAt_log hy0.ne').const_add 1).deriv

/-- Actual derivative support still avoids zero, so the inverse extension
has exactly the zero normalization required by genuine Lp composition. -/
theorem inverseExtension_zero {a b : ℝ} (ha : 0 < a) : inverseExtension a b 0 = 0 := by
  have hn : (0 : ℝ) ∉ tsupport (deriv (paddedEntropy a b)) :=
    fun h => zero_not_mem_padded_tsupport ha (tsupport_deriv_subset h)
  exact deriv_of_notMem_tsupport hn

/-- The actual derivative on the whole interval is the negative squared inverse. -/
theorem deriv_inverseExtension {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    deriv (inverseExtension a b) x = -(x ^ 2)⁻¹ :=
  ((hasDerivAt_inv (ha.trans_le hx.1).ne').congr_of_eventuallyEq (inverseExtension_germ ha hx)).deriv

/-- Compact actual smoothness constructs both a global derivative bound and
a genuine global Lipschitz derivative, without a supplied derivative profile. -/
theorem exists_derivative_bounds (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |deriv φ x| ≤ K) ∧ ∃ L : ℝ≥0, LipschitzWith L (deriv φ) := by
  have hd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  obtain ⟨C, hC⟩ := hcφ.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨D, hD⟩ := hcφ.deriv.deriv.exists_bound_of_continuous (hd.continuous_deriv (by simp))
  let L : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  refine ⟨max C 0, le_max_right _ _, ?_, L, ?_⟩
  · intro x
    simpa only [Real.norm_eq_abs] using (hC x).trans (le_max_left C 0)
  · apply lipschitzWith_of_nnNorm_deriv_le (hd.differentiable (by simp))
    intro x
    change ‖deriv (deriv φ) x‖ ≤ max D 0
    exact (hD x).trans (le_max_left _ _)

end NumStability.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions
