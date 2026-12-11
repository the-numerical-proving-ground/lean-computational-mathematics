import ComputationalMathematics.MeasureTheory.Function.L2CompositionSecants
import ComputationalMathematics.MeasureTheory.Function.BoundedL2ProductFilterLimit

/-!
# Actual scalar composition differentiation along real L2 curves

Actual derivative-extended scalar secants give the
literal difference quotient product. Their derived strong coefficient limit
and genuine Holder strong products give the actual Hilbert path derivative.
No Frechet differentiability of the superposition map is assumed or asserted.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace NumStability.MeasureTheory.Function.L2CompositionPathDerivative

open BoundedL2Product L2CompositionSecants

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [IsProbabilityMeasure μ] in
private theorem product_smul (C : ℝ) (u : Lp ℝ 2 μ)
    (hu : ∀ᵐ p ∂μ, |u p| ≤ C) (v : Lp ℝ 2 μ) (c : ℝ) :
    coefficientProduct μ C u hu (c • v) = c • coefficientProduct μ C u hu v := by
  apply Lp.ext
  filter_upwards [coefficientProduct_readout μ C u hu (c • v),
    coefficientProduct_readout μ C u hu v, Lp.coeFn_smul c v,
    Lp.coeFn_smul c (coefficientProduct μ C u hu v)] with p hp hq hv hc
  rw [hp, hc]
  change u p * (c • v) p = c * coefficientProduct μ C u hu v p
  rw [hv, hq]
  change u p * (c * v p) = c * (u p * v p)
  ring

/-- Actual scalar secants and genuine Holder convergence differentiate
composition along EVERY original Lp2-differentiable real-time curve. -/
theorem compLp_path_hasDerivAt (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (hLip : LipschitzWith ⟨K,hK⟩ φ) (hz : φ 0 = 0)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ))
    (f : ℝ → Lp ℝ 2 μ) (f' : Lp ℝ 2 μ) (t : ℝ) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => hLip.compLp hz (f s))
      (coefficientProduct μ K (derivativeClass μ φ hφ K hb (f t))
        (derivativeClass_bound μ φ hφ K hb (f t)) f') t := by
  have hc : Tendsto f (𝓝[≠] t) (𝓝 (f t)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs := secantClass_tendsto μ φ hφ K hK hb L hL (𝓝[≠] t) (f t) f hc
  have hp := BoundedL2ProductFilterLimit.coefficientProduct_tendsto μ (𝓝[≠] t) K hK
    (fun s => secantClass μ φ hφ K hK hb (f t) (f s)) (slope f t)
    (derivativeClass μ φ hφ K hb (f t)) f'
    (fun s => secantClass_bound μ φ hφ K hK hb (f t) (f s))
    (derivativeClass_bound μ φ hφ K hb (f t)) hs hf.tendsto_slope
  have he (s : ℝ) : slope (fun r => hLip.compLp hz (f r)) t s =
      coefficientProduct μ K (secantClass μ φ hφ K hK hb (f t) (f s))
        (secantClass_bound μ φ hφ K hK hb (f t) (f s)) (slope f t s) := by
    simp only [slope_def_module]
    rw [composition_sub_eq_secant_product μ φ hφ K hK hb hLip hz (f t) (f s), product_smul]
  exact hasDerivAt_iff_tendsto_slope.mpr
    (hp.congr' (Eventually.of_forall fun s => (he s).symm))

end NumStability.MeasureTheory.Function.L2CompositionPathDerivative
