import ComputationalMathematics.Analysis.SpecialFunctions.CompactEntropyExtension
import ComputationalMathematics.MeasureTheory.Function.L2IntegralTaylor
import ComputationalMathematics.Analysis.Probability.Herbst
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Actual entropy continuity under positive bounded original-L2 convergence

The genuine compact entropy extension and proved L2
integral Taylor derivative give continuity of the actual entropy integral.
The actual L2 unit pairing controls the mean; the literal mean-log-mean term
is continuous. No entropy-continuity or preserved-mean profile is supplied.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace NumStability.MeasureTheory.Function.L2PositiveEntropyContinuity

open NumStability.Analysis.SpecialFunctions.CompactEntropyExtension
open NumStability.Probability.Herbst

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [IsProbabilityMeasure μ] in
/-- Actual AE equality preserves both ordinary real integrals defining entropy. -/
theorem entropy_congr_ae {f g : α → ℝ} (h : f =ᵐ[μ] g) : entropy μ f = entropy μ g := by
  have hd := integral_congr_ae (h.fun_comp (fun x : ℝ => x * Real.log x))
  simp only [Function.comp_apply] at hd
  unfold entropy
  rw [integral_congr_ae h, hd]

/-- The genuine original-L2 unit pairing is the literal scalar integral. -/
theorem inner_one_eq_integral (u : Lp ℝ 2 μ) :
    inner ℝ (Lp.const 2 μ (1 : ℝ)) u = ∫ p, u p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ))] with p hp
  rw [hp]
  change inner ℝ (1 : ℝ) (u p) = u p
  exact (RCLike.inner_apply (1 : ℝ) (u p)).trans (by simp)

omit [IsProbabilityMeasure μ] in
/-- The actual positive interval law identifies literal entropy with the
existing genuine compact-extension integral and its literal mean correction. -/
theorem entropy_eq_extension (u : Lp ℝ 2 μ) (a b : ℝ) (ha : 0 < a)
    (hu : ∀ᵐ p ∂μ, u p ∈ Icc a b) :
    entropy μ (u : α → ℝ) = L2IntegralTaylor.functional μ (entropyExtension a b) u -
      (∫ p, u p ∂μ) * Real.log (∫ p, u p ∂μ) := by
  have he : (fun p => u p * Real.log (u p)) =ᵐ[μ] (fun p => entropyExtension a b (u p)) :=
    hu.mono fun p hp => (entropyExtension_eq_mul_log ha hp).symm
  unfold entropy L2IntegralTaylor.functional
  rw [integral_congr_ae he]

/-- The actual Taylor-functional continuity and original-L2 mean pairing
derive entropy convergence along every positive bounded original-L2 limit. -/
theorem entropy_tendsto_of_bounded_L2
    {β : Type*} (l : Filter β) (u : Lp ℝ 2 μ) (v : β → Lp ℝ 2 μ)
    (a b : ℝ) (ha : 0 < a) (hu : ∀ᵐ p ∂μ, u p ∈ Icc a b)
    (hv : ∀ i, ∀ᵐ p ∂μ, v i p ∈ Icc a b) (hlim : Tendsto v l (𝓝 u)) :
    Tendsto (fun i => entropy μ (v i : α → ℝ)) l (𝓝 (entropy μ (u : α → ℝ))) := by
  let F := entropyExtension a b
  have hF : ContDiff ℝ ∞ F := entropyExtension_contDiff ha
  have hz : F 0 = 0 ∧ deriv F 0 = 0 := entropyExtension_zero_and_deriv_zero ha
  obtain ⟨K, hK⟩ := exists_lipschitz_deriv_entropyExtension (b := b) ha
  have hD : ∀ x, HasDerivAt F (deriv F x) x := fun x => (hF.differentiable (by simp) x).hasDerivAt
  have hfunctional := (L2IntegralTaylor.hasFDerivAt_functional μ F (deriv F) K hz.1 hz.2 hD hK u).continuousAt.tendsto.comp hlim
  have hmean : Tendsto (fun i => inner ℝ (Lp.const 2 μ (1 : ℝ)) (v i)) l
      (𝓝 (inner ℝ (Lp.const 2 μ (1 : ℝ)) u)) := tendsto_const_nhds.inner hlim
  simp_rw [inner_one_eq_integral] at hmean
  have hcorrection := (Real.continuous_mul_log.tendsto (∫ p, u p ∂μ)).comp hmean
  have h := hfunctional.sub hcorrection
  rw [← entropy_eq_extension μ u a b ha hu] at h
  exact h.congr' (Eventually.of_forall fun i => (entropy_eq_extension μ (v i) a b ha (hv i)).symm)

end NumStability.MeasureTheory.Function.L2PositiveEntropyContinuity
