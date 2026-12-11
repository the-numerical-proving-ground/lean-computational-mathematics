import Mathlib.MeasureTheory.Function.Holder

/-!
# Actual bounded scalar L2 products and their convergence

Actual AE bounds put the SAME real scalar
representative in Mathlib's existing L-infinity space. The pinned Holder action
L-infinity times L2 to L2 constructs the literal product, using the original
Lp norms. AE readouts prove its actual value and bound. The exact split
uv-u'v'=u(v-v')+v'(u-u') and genuine Holder norm bounds derive the product error
estimate and L2 convergence. For a coefficient bounded by `C`, the product has operator
norm at most `C` and is `C`-Lipschitz in its L2 factor. No product or convergence profile
is supplied.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NumStability.MeasureTheory.Function.BoundedL2Product

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩

omit [IsProbabilityMeasure μ] in
private theorem infinity_memLp (C : ℝ) (u : Lp ℝ 2 μ) (hu : ∀ᵐ p ∂μ, |u p| ≤ C) :
    MemLp (u : α → ℝ) ∞ μ :=
  memLp_top_of_bound (Lp.aestronglyMeasurable u) C
    (hu.mono fun p hp => by simpa only [Real.norm_eq_abs] using hp)

/-- The same actual scalar representative, in the existing L-infinity norm rather than any replacement norm. -/
def boundedInfinity (C : ℝ) (u : Lp ℝ 2 μ) (hu : ∀ᵐ p ∂μ, |u p| ≤ C) : Lp ℝ ∞ μ :=
  (infinity_memLp μ C u hu).toLp (u : α → ℝ)

omit [IsProbabilityMeasure μ] in
/-- The constructed L-infinity class is literally the SAME scalar almost everywhere. -/
theorem boundedInfinity_readout (C : ℝ) (u : Lp ℝ 2 μ) (hu : ∀ᵐ p ∂μ, |u p| ≤ C) :
    (boundedInfinity μ C u hu : α → ℝ) =ᵐ[μ] (u : α → ℝ) :=
  (infinity_memLp μ C u hu).coeFn_toLp

/-- The actual AE scalar bound derives the existing L-infinity norm bound. -/
theorem norm_boundedInfinity_le (C : ℝ) (hC : 0 ≤ C) (u : Lp ℝ 2 μ)
    (hu : ∀ᵐ p ∂μ, |u p| ≤ C) : ‖boundedInfinity μ C u hu‖ ≤ C := by
  have hb : ∀ᵐ p ∂μ, ‖boundedInfinity μ C u hu p‖ ≤ C := by
    filter_upwards [boundedInfinity_readout μ C u hu, hu] with p hp hq
    rw [Real.norm_eq_abs, hp]
    exact hq
  have hh := Lp.norm_le_of_ae_bound hC hb
  simpa [measureUnivNNReal] using hh

/-- Mathlib's genuine Holder construction, with actual literal product readout proved below. -/
def coefficientProduct (C : ℝ) (u : Lp ℝ 2 μ) (hu : ∀ᵐ p ∂μ, |u p| ≤ C)
    (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (boundedInfinity μ C u hu • v : Lp ℝ 2 μ)

omit [IsProbabilityMeasure μ] in
/-- Actual Holder and toLp readouts identify the constructed L2 product. -/
theorem coefficientProduct_readout (C : ℝ) (u : Lp ℝ 2 μ)
    (hu : ∀ᵐ p ∂μ, |u p| ≤ C) (v : Lp ℝ 2 μ) :
    (coefficientProduct μ C u hu v : α → ℝ) =ᵐ[μ] fun p => u p * v p := by
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (boundedInfinity μ C u hu) v,
    boundedInfinity_readout μ C u hu] with p hp hq
  dsimp only [coefficientProduct]
  rw [hp]
  change boundedInfinity μ C u hu p * v p = u p * v p
  rw [hq]

omit [IsProbabilityMeasure μ] in
/-- Actual coefficient bounds give the genuine product bound, including zero bounds. -/
theorem coefficientProduct_bound (C D : ℝ) (hC : 0 ≤ C) (u v : Lp ℝ 2 μ)
    (hu : ∀ᵐ p ∂μ, |u p| ≤ C) (hv : ∀ᵐ p ∂μ, |v p| ≤ D) :
    ∀ᵐ p ∂μ, |coefficientProduct μ C u hu v p| ≤ C * D := by
  filter_upwards [coefficientProduct_readout μ C u hu v, hu, hv] with p hp hq hr
  rw [hp, abs_mul]
  exact mul_le_mul hq hr (abs_nonneg _) hC

/-- The product with a coefficient bounded by `C` has operator norm at most `C`. -/
theorem coefficientProduct_norm_le (C : ℝ) (hC : 0 ≤ C) (u v : Lp ℝ 2 μ)
    (hu : ∀ᵐ p ∂μ, |u p| ≤ C) :
    ‖coefficientProduct μ C u hu v‖ ≤ C * ‖v‖ :=
  (Lp.norm_smul_le (r := (2 : ℝ≥0∞)) (boundedInfinity μ C u hu) v).trans
    (mul_le_mul_of_nonneg_right (norm_boundedInfinity_le μ C hC u hu) (norm_nonneg _))

/-- The product with a coefficient bounded by `C` is `C`-Lipschitz in its L2 factor. -/
theorem coefficientProduct_sub_norm_le (C : ℝ) (hC : 0 ≤ C) (u v w : Lp ℝ 2 μ)
    (hu : ∀ᵐ p ∂μ, |u p| ≤ C) :
    ‖coefficientProduct μ C u hu v - coefficientProduct μ C u hu w‖ ≤ C * ‖v - w‖ := by
  have he : coefficientProduct μ C u hu v - coefficientProduct μ C u hu w =
      coefficientProduct μ C u hu (v - w) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (coefficientProduct μ C u hu v) (coefficientProduct μ C u hu w),
      coefficientProduct_readout μ C u hu v, coefficientProduct_readout μ C u hu w,
      coefficientProduct_readout μ C u hu (v - w), Lp.coeFn_sub v w] with p hsub hv hw hprod hdiff
    rw [hsub, Pi.sub_apply, hv, hw, hprod, hdiff]
    change u p * v p - u p * w p = u p * (v p - w p)
    ring
  rw [he]
  exact coefficientProduct_norm_le μ C hC u (v - w) hu

/-- The actual scalar product split and Holder bounds prove the needed quantitative L2 error estimate. -/
theorem coefficientProduct_error_le (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (u u' v v' : Lp ℝ 2 μ) (hu : ∀ᵐ p ∂μ, |u p| ≤ C)
    (hu' : ∀ᵐ p ∂μ, |u' p| ≤ C) (hv' : ∀ᵐ p ∂μ, |v' p| ≤ D) :
    ‖coefficientProduct μ C u hu v - coefficientProduct μ C u' hu' v'‖ ≤
      C * ‖v - v'‖ + D * ‖u - u'‖ := by
  let A : Lp ℝ 2 μ := boundedInfinity μ C u hu • (v - v')
  let B : Lp ℝ 2 μ := boundedInfinity μ D v' hv' • (u - u')
  have he : coefficientProduct μ C u hu v - coefficientProduct μ C u' hu' v' = A + B := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (coefficientProduct μ C u hu v) (coefficientProduct μ C u' hu' v'),
      coefficientProduct_readout μ C u hu v, coefficientProduct_readout μ C u' hu' v',
      Lp.coeFn_add A B, Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (boundedInfinity μ C u hu) (v - v'),
      Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (boundedInfinity μ D v' hv') (u - u'),
      Lp.coeFn_sub v v', Lp.coeFn_sub u u', boundedInfinity_readout μ C u hu,
      boundedInfinity_readout μ D v' hv'] with p hs hp hq ha hb hc hVsub hUsub hi hj
    rw [hs, Pi.sub_apply, hp, hq, ha, Pi.add_apply, hb, hc]
    change u p * v p - u' p * v' p =
      boundedInfinity μ C u hu p * (v - v') p + boundedInfinity μ D v' hv' p * (u - u') p
    rw [hi, hj, hVsub, hUsub]
    change u p * v p - u' p * v' p = u p * (v p - v' p) + v' p * (u p - u' p)
    ring
  rw [he]
  exact (norm_add_le A B).trans (add_le_add
    (coefficientProduct_norm_le μ C hC u (v - v') hu)
    (coefficientProduct_norm_le μ D hD v' (u - u') hv'))

/-- Genuine L2 convergence plus actual uniform coefficient bounds yields L2 convergence of the
constructed products, along any filter. -/
theorem coefficientProduct_tendsto {β : Type*} {l : Filter β} (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (u v : β → Lp ℝ 2 μ) (u' v' : Lp ℝ 2 μ)
    (hu : ∀ n, ∀ᵐ p ∂μ, |u n p| ≤ C) (hu' : ∀ᵐ p ∂μ, |u' p| ≤ C)
    (hv' : ∀ᵐ p ∂μ, |v' p| ≤ D)
    (hlimu : Tendsto u l (𝓝 u')) (hlimv : Tendsto v l (𝓝 v')) :
    Tendsto (fun n => coefficientProduct μ C (u n) (hu n) (v n)) l
      (𝓝 (coefficientProduct μ C u' hu' v')) := by
  have hnU : Tendsto (fun n => ‖u n - u'‖) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hlimu.sub_const u').norm
  have hnV : Tendsto (fun n => ‖v n - v'‖) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hlimv.sub_const v').norm
  have he : Tendsto (fun n => coefficientProduct μ C (u n) (hu n) (v n) -
      coefficientProduct μ C u' hu' v') l (𝓝 0) := by
    apply squeeze_zero_norm (fun n => coefficientProduct_error_le μ C D hC hD
      (u n) u' (v n) v' (hu n) hu' hv')
    simpa only [mul_zero, add_zero] using (hnV.const_mul C).add (hnU.const_mul D)
  simpa only [sub_add_cancel, zero_add] using he.add_const (coefficientProduct μ C u' hu' v')

end NumStability.MeasureTheory.Function.BoundedL2Product
