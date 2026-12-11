import ComputationalMathematics.Analysis.Calculus.BoundedDerivativeSecants
import ComputationalMathematics.MeasureTheory.Function.BoundedL2Product
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Actual derivative and secant coefficients in the original real L2 space

Literal measurable scalar derivatives and extended
secants, with their genuine uniform bounds, construct original-L2 classes.
The scalar Taylor bound gives strong secant convergence and the literal
Holder-product identity for actual composition differences.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace NumStability.MeasureTheory.Function.L2CompositionSecants

open NumStability.Analysis.Calculus.BoundedDerivativeSecants
open BoundedL2Product

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem derivative_memLp (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hb : ∀ x, |deriv φ x| ≤ K) (x : Lp ℝ 2 μ) :
    MemLp (fun p => deriv φ (x p)) 2 μ :=
  MemLp.of_bound ((hφ.continuous_deriv (by simp)).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable x)) K (Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs] using hb (x p))

/-- The literal scalar derivative coefficient, in the SAME actual L2 space. -/
def derivativeClass (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hb : ∀ x, |deriv φ x| ≤ K) (x : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (derivative_memLp μ φ hφ K hb x).toLp (fun p => deriv φ (x p))

/-- Actual toLp readout identifies the scalar derivative almost everywhere. -/
theorem derivativeClass_readout (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hb : ∀ x, |deriv φ x| ≤ K) (x : Lp ℝ 2 μ) :
    (derivativeClass μ φ hφ K hb x : α → ℝ) =ᵐ[μ] (fun p => deriv φ (x p)) :=
  (derivative_memLp μ φ hφ K hb x).coeFn_toLp

/-- The actual global derivative bound gives the actual coefficient bound. -/
theorem derivativeClass_bound (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hb : ∀ x, |deriv φ x| ≤ K) (x : Lp ℝ 2 μ) :
    ∀ᵐ p ∂μ, |derivativeClass μ φ hφ K hb x p| ≤ K := by
  filter_upwards [derivativeClass_readout μ φ hφ K hb x] with p hp
  rw [hp]
  exact hb (x p)

private theorem measurable_dslope (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Measurable (fun p : ℝ × ℝ => dslope φ p.1 p.2) := by
  classical
  simp_rw [dslope_formula]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
    ((hφ.continuous_deriv (by simp)).measurable.comp measurable_fst)
    (((hφ.continuous.measurable.comp measurable_snd).sub
      (hφ.continuous.measurable.comp measurable_fst)).div (measurable_snd.sub measurable_fst))

private theorem secant_memLp (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K) (x y : Lp ℝ 2 μ) :
    MemLp (fun p => dslope φ (x p) (y p)) 2 μ := by
  have hm : AEMeasurable (fun p => dslope φ (x p) (y p)) μ :=
    (measurable_dslope φ hφ).comp_aemeasurable
      ((Lp.aestronglyMeasurable x).aemeasurable.prodMk (Lp.aestronglyMeasurable y).aemeasurable)
  exact MemLp.of_bound hm.aestronglyMeasurable K (Eventually.of_forall fun p => by
    simpa only [Real.norm_eq_abs] using
      dslope_abs_le φ (hφ.differentiable (by simp)) K hK hb (x p) (y p))

/-- The actual derivative-extended secant as an original-L2 class. -/
def secantClass (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K) (x y : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (secant_memLp μ φ hφ K hK hb x y).toLp (fun p => dslope φ (x p) (y p))

/-- Genuine scalar secants are the actual AE values of the constructed class. -/
theorem secantClass_readout (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K) (x y : Lp ℝ 2 μ) :
    (secantClass μ φ hφ K hK hb x y : α → ℝ) =ᵐ[μ] (fun p => dslope φ (x p) (y p)) :=
  (secant_memLp μ φ hφ K hK hb x y).coeFn_toLp

/-- Actual mean value gives the SAME global bound on every secant class. -/
theorem secantClass_bound (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K) (x y : Lp ℝ 2 μ) :
    ∀ᵐ p ∂μ, |secantClass μ φ hφ K hK hb x y p| ≤ K := by
  filter_upwards [secantClass_readout μ φ hφ K hK hb x y] with p hp
  rw [hp]
  exact dslope_abs_le φ (hφ.differentiable (by simp)) K hK hb (x p) (y p)

/-- Literal scalar Taylor error transfers to the original L2 norm. -/
theorem secantClass_sub_derivative_norm_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ)) (x y : Lp ℝ 2 μ) :
    ‖secantClass μ φ hφ K hK hb x y - derivativeClass μ φ hφ K hb x‖ ≤ (L : ℝ)*‖y-x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (secantClass μ φ hφ K hK hb x y) (derivativeClass μ φ hφ K hb x),
    secantClass_readout μ φ hφ K hK hb x y, derivativeClass_readout μ φ hφ K hb x,
    Lp.coeFn_sub y x] with p hp hs hd hy
  rw [hp, hy, Pi.sub_apply, hs, hd, Real.norm_eq_abs, Real.norm_eq_abs]
  exact dslope_error_le φ (hφ.differentiable (by simp)) L hL (x p) (y p)

/-- Actual strong input convergence along ANY filter forces strong secant
convergence to the actual scalar derivative class. -/
theorem secantClass_tendsto (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ))
    {β : Type*} (l : Filter β) (x : Lp ℝ 2 μ) (y : β → Lp ℝ 2 μ)
    (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => secantClass μ φ hφ K hK hb x (y i)) l
      (𝓝 (derivativeClass μ φ hφ K hb x)) := by
  have hn : Tendsto (fun i => ‖y i-x‖) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hy.sub_const x).norm
  have he : Tendsto (fun i => secantClass μ φ hφ K hK hb x (y i) -
      derivativeClass μ φ hφ K hb x) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => secantClass_sub_derivative_norm_le μ φ hφ K hK hb L hL x (y i))
    simpa only [mul_zero] using hn.const_mul (L : ℝ)
  simpa only [sub_add_cancel, zero_add] using he.add_const (derivativeClass μ φ hφ K hb x)

/-- The genuine scalar secant identity gives the literal actual Holder
product for every composition difference, including equal scalar inputs. -/
theorem composition_sub_eq_secant_product (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (hLip : LipschitzWith ⟨K,hK⟩ φ) (hz : φ 0 = 0) (x y : Lp ℝ 2 μ) :
    hLip.compLp hz y - hLip.compLp hz x =
      coefficientProduct μ K (secantClass μ φ hφ K hK hb x y)
        (secantClass_bound μ φ hφ K hK hb x y) (y-x) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (hLip.compLp hz y) (hLip.compLp hz x),
    hLip.coeFn_compLp hz y, hLip.coeFn_compLp hz x,
    coefficientProduct_readout μ K (secantClass μ φ hφ K hK hb x y)
      (secantClass_bound μ φ hφ K hK hb x y) (y-x),
    secantClass_readout μ φ hφ K hK hb x y, Lp.coeFn_sub y x] with p hs hy hx hp hsec hd
  rw [hs, Pi.sub_apply, hy, hx, hp, hsec, hd]
  change φ (y p)-φ (x p) = dslope φ (x p) (y p)*(y p-x p)
  simpa only [smul_eq_mul, mul_comm] using (sub_smul_dslope φ (x p) (y p)).symm

end NumStability.MeasureTheory.Function.L2CompositionSecants
