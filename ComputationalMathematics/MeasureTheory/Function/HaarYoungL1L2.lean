import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual L1-L2 Young estimate for nonnegative scalar Haar kernels

Actual L2 inner-product Cauchy-Schwarz
proves scalar integral Cauchy-Schwarz. Applying it to sqrt(kappa) and
sqrt(kappa) times f proves the actual weighted integral bound and actual
integrability, without a Jensen/norm callback. For an actual original Haar L2
input, the already proved L1 convolution/Fubini theorem applied to its SQUARE
derives the needed weighted square integrability almost everywhere and its
exact total integral. The resulting bound proves genuine MemLp2 membership
and the sharp original L2 norm bound for the literal convolution.

No derivative/H1 premise on the input, commutator estimate, new norm or
convolution-bound profile is used. Kernel nonnegativity and actual L1
integrability are ordinary explicit hypotheses. All original finite-dimensional
real model norms and dimension zero are retained. Mollifier dilation moments
and Friedrichs commutator convergence remain separate.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal Convolution

namespace NumStability.MeasureTheory.Function.HaarYoungL1L2

section Scalar
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem norm_sq_toLp {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  change f x * f x = f x ^ 2
  ring

/-- Genuine L2 Cauchy-Schwarz derives integrability and the squared scalar product-integral bound. -/
theorem integral_product_sq_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  let F := hf.toLp f
  let G := hg.toLp g
  have he : (fun x => inner ℝ (F x) (G x)) =ᵐ[μ] fun x => f x * g x := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change (hg.toLp g) x * (hf.toLp f) x = f x * g x
    rw [hx, hy]
    ring
  have hI := (L2.integrable_inner (𝕜 := ℝ) F G).congr he
  have hi : inner ℝ F G = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae he
  have hF : ‖F‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := norm_sq_toLp μ hf
  have hG : ‖G‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := norm_sq_toLp μ hg
  have hc : |inner ℝ F G| ≤ ‖F‖ * ‖G‖ := abs_real_inner_le_norm F G
  have hs := (sq_le_sq₀ (abs_nonneg (inner ℝ F G))
    (mul_nonneg (norm_nonneg F) (norm_nonneg G))).mpr hc
  refine ⟨hI, ?_⟩
  calc
    _ = (inner ℝ F G) ^ 2 := by rw [hi]
    _ ≤ ‖F‖ ^ 2 * ‖G‖ ^ 2 := by simpa only [sq_abs, mul_pow] using hs
    _ = _ := by rw [hF, hG]

/-- Actual square-root factorization gives weighted Cauchy-Schwarz and true integrability. -/
theorem weighted_integral_sq_le (κ f : α → ℝ) (hκ : Integrable κ μ) (hκ0 : ∀ x, 0 ≤ κ x)
    (hf : AEStronglyMeasurable f μ) (hQ : Integrable (fun x => κ x * f x ^ 2) μ) :
    Integrable (fun x => κ x * f x) μ ∧
      (∫ x, κ x * f x ∂μ) ^ 2 ≤ (∫ x, κ x ∂μ) * (∫ x, κ x * f x ^ 2 ∂μ) := by
  have hp : AEStronglyMeasurable (fun x => Real.sqrt (κ x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hκ.aestronglyMeasurable
  have hpsq : (fun x => Real.sqrt (κ x) ^ 2) = κ :=
    funext fun x => Real.sq_sqrt (hκ0 x)
  have hqsq : (fun x => (Real.sqrt (κ x) * f x) ^ 2) = (fun x => κ x * f x ^ 2) := by
    funext x
    rw [mul_pow, Real.sq_sqrt (hκ0 x)]
  have hpI : Integrable (fun x => Real.sqrt (κ x) ^ 2) μ := by rw [hpsq]; exact hκ
  have hqI : Integrable (fun x => (Real.sqrt (κ x) * f x) ^ 2) μ := by rw [hqsq]; exact hQ
  have hp2 : MemLp (fun x => Real.sqrt (κ x)) 2 μ := (memLp_two_iff_integrable_sq hp).mpr hpI
  have hq2 : MemLp (fun x => Real.sqrt (κ x) * f x) 2 μ :=
    (memLp_two_iff_integrable_sq (hp.mul hf)).mpr hqI
  have hprod : (fun x => Real.sqrt (κ x) * (Real.sqrt (κ x) * f x)) =
      (fun x => κ x * f x) := by
    funext x
    calc
      _ = Real.sqrt (κ x) ^ 2 * f x := by ring
      _ = _ := by rw [Real.sq_sqrt (hκ0 x)]
  obtain ⟨hI, hb⟩ := integral_product_sq_le μ hp2 hq2
  rw [hprod] at hI hb
  refine ⟨hI, ?_⟩
  simpa only [hpsq, hqsq] using hb

end Scalar

section Haar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The literal scalar Haar convolution on the existing representatives. -/
def youngConvolution (κ : E → ℝ) (w : Lp ℝ 2 μ) (x : E) : ℝ :=
  ∫ y, κ y * w (x - y) ∂μ

/-- The literal nonnegative square majorant; no square-integrability profile is supplied. -/
def squareConvolution (κ : E → ℝ) (w : Lp ℝ 2 μ) (x : E) : ℝ :=
  ∫ y, κ y * w (x - y) ^ 2 ∂μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem integral_sq_Lp (w : Lp ℝ 2 μ) : (∫ x, w x ^ 2 ∂μ) = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  change w x ^ 2 = w x * w x
  ring

/-- Actual L1 convolution and Fubini applied to |w| squared derive the integrable majorant and exact total mass. -/
theorem square_convolution_integrable (κ : E → ℝ) (hκ : Integrable κ μ) (w : Lp ℝ 2 μ) :
    Integrable (squareConvolution μ κ w) μ ∧
      (∫ x, squareConvolution μ κ w x ∂μ) = (∫ y, κ y ∂μ) * ‖w‖ ^ 2 ∧
      ∀ᵐ x ∂μ, Integrable (fun y => κ y * w (x - y) ^ 2) μ := by
  have hw2 : Integrable (fun x => w x ^ 2) μ := (Lp.memLp w).integrable_sq
  have hI := hκ.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hw2
  refine ⟨hI, ?_,
    hκ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hw2⟩
  have hi := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hκ hw2
  change (∫ x, squareConvolution μ κ w x ∂μ) =
    (∫ y, κ y ∂μ) * (∫ x, w x ^ 2 ∂μ) at hi
  rwa [integral_sq_Lp] at hi

private theorem convolution_aestronglyMeasurable (κ : E → ℝ) (hκ : Integrable κ μ)
    (w : Lp ℝ 2 μ) : AEStronglyMeasurable (youngConvolution μ κ w) μ := by
  have h := hκ.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (Lp.aestronglyMeasurable w)
  exact h.integral_prod_right'

/-- Weighted Cauchy-Schwarz proves true AE integrability and the pointwise square bound for the actual L1-L2 convolution. -/
theorem young_convolution_ae_bound (κ : E → ℝ) (hκ : Integrable κ μ) (hκ0 : ∀ y, 0 ≤ κ y)
    (w : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => κ y * w (x - y)) μ ∧
      youngConvolution μ κ w x ^ 2 ≤ (∫ y, κ y ∂μ) * squareConvolution μ κ w x := by
  filter_upwards [(square_convolution_integrable μ κ hκ w).2.2] with x hx
  have hf : AEStronglyMeasurable (fun y => w (x - y)) μ :=
    (Lp.aestronglyMeasurable w).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant μ x)
  exact weighted_integral_sq_le μ κ (fun y => w (x - y)) hκ hκ0 hf hx

/-- Actual integrable square majorant and genuine measurability prove MemLp2, not an assumed convolution bound. -/
theorem young_convolution_memLp (κ : E → ℝ) (hκ : Integrable κ μ) (hκ0 : ∀ y, 0 ≤ κ y)
    (w : Lp ℝ 2 μ) : MemLp (youngConvolution μ κ w) 2 μ := by
  have hm := convolution_aestronglyMeasurable μ κ hκ w
  apply (memLp_two_iff_integrable_sq hm).mpr
  have hQ := (square_convolution_integrable μ κ hκ w).1
  have hA : Integrable (fun x => (∫ y, κ y ∂μ) * squareConvolution μ κ w x) μ :=
    hQ.const_mul (∫ y, κ y ∂μ)
  apply hA.mono' ((continuous_pow 2).comp_aestronglyMeasurable hm)
  filter_upwards [young_convolution_ae_bound μ κ hκ hκ0 w] with x hx
  change |youngConvolution μ κ w x ^ 2| ≤ _
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hx.2

/-- The sharp actual Young bound holds for the constructed actual L2 class in its unchanged norm. -/
theorem young_convolution_norm_le (κ : E → ℝ) (hκ : Integrable κ μ) (hκ0 : ∀ y, 0 ≤ κ y)
    (w : Lp ℝ 2 μ) :
    ‖(young_convolution_memLp μ κ hκ hκ0 w).toLp (youngConvolution μ κ w)‖ ≤
      (∫ y, κ y ∂μ) * ‖w‖ := by
  have hF := young_convolution_memLp μ κ hκ hκ0 w
  have hQ := square_convolution_integrable μ κ hκ w
  have hbound : (∫ x, youngConvolution μ κ w x ^ 2 ∂μ) ≤
      (∫ y, κ y ∂μ) * (∫ x, squareConvolution μ κ w x ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hF.integrable_sq (hQ.1.const_mul (∫ y, κ y ∂μ))
      ((young_convolution_ae_bound μ κ hκ hκ0 w).mono fun _ hx => hx.2)
  have hA : 0 ≤ ∫ y, κ y ∂μ := integral_nonneg hκ0
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg w))).mp
  calc
    _ = ∫ x, youngConvolution μ κ w x ^ 2 ∂μ := norm_sq_toLp μ hF
    _ ≤ (∫ y, κ y ∂μ) * (∫ x, squareConvolution μ κ w x ∂μ) := hbound
    _ = ((∫ y, κ y ∂μ) * ‖w‖) ^ 2 := by rw [hQ.2.1]; ring

end Haar
end NumStability.MeasureTheory.Function.HaarYoungL1L2
