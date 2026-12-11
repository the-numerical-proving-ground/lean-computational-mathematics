import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Integral representation of the real logarithm

For every positive real x, the inverse-difference kernel on (0,infinity) is
Lebesgue integrable and its integral equals log x. Its antiderivative is the
difference log(1+t)-log(x+t), which tends to zero. The sign of the kernel gives
integrability through the improper fundamental theorem of calculus.
-/

open MeasureTheory Filter Set
open scoped Topology
namespace NumStability.RealLogIntegral

lemma antiderivative_tendsto {x : ℝ} (hx : 0<x) :
    Tendsto (fun t : ℝ => Real.log (1+t)-Real.log (x+t)) atTop (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => (x+t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have ha : Tendsto (fun t : ℝ => 1+(1-x)*(x+t)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hi)
  have he : (fun t : ℝ => (1+t)/(x+t)) =ᶠ[atTop]
      (fun t : ℝ => 1+(1-x)*(x+t)⁻¹) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hn : x+t≠0 := ne_of_gt (by linarith)
    field_simp
    ring
  have hr : Tendsto (fun t : ℝ => (1+t)/(x+t)) atTop (𝓝 1) := ha.congr' he.symm
  have hl : Tendsto (fun t : ℝ => Real.log ((1+t)/(x+t))) atTop (𝓝 0) := by
    simpa using! (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hr
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))

lemma antiderivative_hasDerivAt {x t : ℝ} (hx : 0<x) (ht : 0≤t) :
    HasDerivAt (fun t : ℝ => Real.log (1+t)-Real.log (x+t))
      (1/(1+t)-1/(x+t)) t := by
  have h1 := (Real.hasDerivAt_log (ne_of_gt (by linarith : 0<1+t))).comp t
    ((hasDerivAt_id t).const_add 1)
  have h2 := (Real.hasDerivAt_log (ne_of_gt (by linarith : 0<x+t))).comp t
    ((hasDerivAt_id t).const_add x)
  simpa [one_div] using! h1.sub h2

/-- Actual Lebesgue integrability and positive-real logarithm identity. -/
theorem positive_log_integral (x : ℝ) (hx : 0<x) :
    IntegrableOn (fun t : ℝ => 1/(1+t)-1/(x+t)) (Ioi 0) volume ∧
      (∫ t in Ioi (0:ℝ), (1/(1+t)-1/(x+t))) = Real.log x := by
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt
      (fun t : ℝ => Real.log (1+t)-Real.log (x+t)) (1/(1+t)-1/(x+t)) t :=
    fun t ht => antiderivative_hasDerivAt hx ht
  have hl := antiderivative_tendsto hx
  have hi : IntegrableOn (fun t : ℝ => 1/(1+t)-1/(x+t)) (Ioi 0) volume := by
    by_cases h : 1≤x
    · apply integrableOn_Ioi_deriv_of_nonneg' hd _ hl
      intro t ht
      have htpos : (0 : ℝ)<t := ht
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    · apply integrableOn_Ioi_deriv_of_nonpos' hd _ hl
      intro t ht
      have htpos : (0 : ℝ)<t := ht
      exact sub_nonpos.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  refine ⟨hi, ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl
end NumStability.RealLogIntegral
