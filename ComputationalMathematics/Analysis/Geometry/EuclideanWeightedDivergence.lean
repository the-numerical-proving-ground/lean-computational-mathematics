import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Actual Euclidean divergence and weighted integration by parts

Divergence is the trace of the actual Frechet
derivative. Compact support and C1 regularity prove every required integral
is defined. The pinned directional-derivative integration-by-parts theorem
and an actual finite basis prove that its integral is zero against literal
basis Haar measure. Applying this to the actual product rho times V proves
weighted divergence and integration by parts, without an assumed IBP law or
density derivative profile. Every finite dimension, including zero, and the
original norm and actual finite basis are retained.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Measure Filter
open scoped Topology BigOperators

namespace NumStability.Analysis.Geometry.EuclideanWeightedDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def traceCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))

/-- Divergence is the literal trace of the actual derivative endomorphism. -/
def divergence (W : E → E) (x : E) : ℝ := traceCLM (fderiv ℝ W x)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_divergence (W : E → E) (hW : ContDiff ℝ 1 W) :
    Continuous (divergence W) :=
  traceCLM.continuous.comp (hW.continuous_fderiv one_ne_zero)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compactSupport_divergence (W : E → E) (hW : HasCompactSupport W) :
    HasCompactSupport (divergence W) :=
  (hW.fderiv ℝ).comp_left (map_zero traceCLM)

/-- A true scalar directional derivative has zero integral when its C1
primitive has compact support. The Haar integration-by-parts theorem is
applied to the actual constant function one, with integrability proved here. -/
theorem integral_fderiv_apply_eq_zero (μ : Measure E) [IsAddHaarMeasure μ]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hcomp : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have hIf : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport hcomp
  have hId : Integrable (fun x => fderiv ℝ f x v) μ :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcomp.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ : E => (1 : ℝ)) (g := f) (v := v)
    (by
      simpa only [fderiv_const_apply, zero_apply, zero_mul] using!
        (integrable_zero E ℝ μ))
    (by simpa only [one_mul] using hId)
    (by simpa only [one_mul] using hIf)
    (fun _x _hx => differentiableAt_const (1 : ℝ))
    (fun x _hx => hf.differentiable_one x)
  simpa only [one_mul, fderiv_const_apply, zero_apply,
    zero_mul, integral_zero, neg_zero] using h

variable {ι : Type*} [Fintype ι]

private def coordinateCLM (e : Module.Basis ι ℝ E) (i : ι) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (e.coord i)

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
private theorem coordinateCLM_apply (e : Module.Basis ι ℝ E) (i : ι) (v : E) :
    coordinateCLM e i v = e.repr v i := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem divergence_eq_sum (e : Module.Basis ι ℝ E) (W : E → E) (x : E) :
    divergence W x = ∑ i, coordinateCLM e i (fderiv ℝ W x (e i)) := by
  classical
  change LinearMap.trace ℝ E (fderiv ℝ W x).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, coordinateCLM_apply,
    ContinuousLinearMap.coe_coe]

/-- The actual divergence of a C1 compactly supported field integrates to
zero for the actual Haar measure normalized by any given finite basis. -/
theorem integral_divergence_eq_zero (e : Module.Basis ι ℝ E) (W : E → E)
    (hW : ContDiff ℝ 1 W) (hcomp : HasCompactSupport W) :
    (∫ x, divergence W x ∂e.addHaar) = 0 := by
  classical
  have hI (i : ι) : Integrable
      (fun x => coordinateCLM e i (fderiv ℝ W x (e i))) e.addHaar :=
    ((coordinateCLM e i).continuous.comp
      ((hW.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        ((hcomp.fderiv_apply ℝ (e i)).comp_left (map_zero (coordinateCLM e i)))
  have hz (i : ι) : (∫ x, coordinateCLM e i (fderiv ℝ W x (e i)) ∂e.addHaar) = 0 := by
    let f : E → ℝ := fun x => coordinateCLM e i (W x)
    have hf : ContDiff ℝ 1 f := (coordinateCLM e i).contDiff.comp hW
    have hfc : HasCompactSupport f := hcomp.comp_left (map_zero (coordinateCLM e i))
    have hactual (x : E) : fderiv ℝ f x (e i) =
        coordinateCLM e i (fderiv ℝ W x (e i)) := by
      have h := ((coordinateCLM e i).hasFDerivAt (x := W x)).comp x
        (hW.differentiable_one x).hasFDerivAt
      change fderiv ℝ ((coordinateCLM e i) ∘ W) x (e i) = _
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun L : E →L[ℝ] ℝ => L (e i)) h.fderiv
    simpa only [hactual] using integral_fderiv_apply_eq_zero e.addHaar f hf hfc (e i)
  calc
    (∫ x, divergence W x ∂e.addHaar) =
        ∫ x, ∑ i, coordinateCLM e i (fderiv ℝ W x (e i)) ∂e.addHaar :=
      integral_congr_ae (Eventually.of_forall (divergence_eq_sum e W))
    _ = ∑ i, ∫ x, coordinateCLM e i (fderiv ℝ W x (e i)) ∂e.addHaar :=
      integral_finsetSum Finset.univ (fun i _hi => hI i)
    _ = 0 := by simp only [hz, Finset.sum_const_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The genuine scalar-times-field product rule, followed by trace of the
actual rank-one derivative, proves the divergence product formula. -/
theorem divergence_smul (ρ : E → ℝ) (V : E → E) (x : E)
    (hρ : DifferentiableAt ℝ ρ x) (hV : DifferentiableAt ℝ V x) :
    divergence (fun y => ρ y • V y) x =
      ρ x * divergence V x + fderiv ℝ ρ x (V x) := by
  change LinearMap.trace ℝ E (fderiv ℝ (fun y => ρ y • V y) x).toLinearMap =
    ρ x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap + fderiv ℝ ρ x (V x)
  rw [fderiv_fun_smul hρ hV]
  change LinearMap.trace ℝ E
      (ρ x • (fderiv ℝ V x).toLinearMap + (fderiv ℝ ρ x).toLinearMap.smulRight (V x)) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul,
    ContinuousLinearMap.coe_coe]

/-- Unweighted integration by parts for an actual scalar test function and
an actual compactly supported C1 vector field. All integrability is derived. -/
theorem integral_mul_divergence_eq_neg_fderiv_apply (e : Module.Basis ι ℝ E)
    (f : E → ℝ) (W : E → E) (hf : ContDiff ℝ 1 f) (hW : ContDiff ℝ 1 W)
    (hcomp : HasCompactSupport W) :
    (∫ x, f x * divergence W x ∂e.addHaar) =
      -(∫ x, fderiv ℝ f x (W x) ∂e.addHaar) := by
  have hIleft : Integrable (fun x => f x * divergence W x) e.addHaar :=
    (hf.continuous.mul (continuous_divergence W hW)).integrable_of_hasCompactSupport
      (compactSupport_divergence W hcomp).mul_left
  have hcompactRight : HasCompactSupport (fun x => fderiv ℝ f x (W x)) := by
    have hz := hcomp
    rw [hasCompactSupport_iff_eventuallyEq] at hz ⊢
    filter_upwards [hz] with x hx
    have hx0 : W x = 0 := by simpa only [Pi.zero_apply] using hx
    change fderiv ℝ f x (W x) = 0
    rw [hx0, map_zero]
  have hIright : Integrable (fun x => fderiv ℝ f x (W x)) e.addHaar :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply hW.continuous).integrable_of_hasCompactSupport
      hcompactRight
  have hzero := integral_divergence_eq_zero e (fun x => f x • W x) (hf.smul hW) hcomp.smul_left
  have hp (x : E) := divergence_smul f W x (hf.differentiable_one x) (hW.differentiable_one x)
  have hsum : (∫ x, f x * divergence W x ∂e.addHaar) +
      (∫ x, fderiv ℝ f x (W x) ∂e.addHaar) = 0 := by
    calc
      _ = ∫ x, f x * divergence W x + fderiv ℝ f x (W x) ∂e.addHaar :=
        (integral_add hIleft hIright).symm
      _ = ∫ x, divergence (fun y => f y • W y) x ∂e.addHaar :=
        integral_congr_ae (Eventually.of_forall (fun x => (hp x).symm))
      _ = 0 := hzero
  linarith only [hsum]

/-- The actual density-weighted divergence, with no supplied derivative law. -/
def weightedDivergence (ρ : E → ℝ) (V : E → E) (x : E) : ℝ :=
  (ρ x)⁻¹ * divergence (fun y => ρ y • V y) x

omit [MeasurableSpace E] [BorelSpace E] in
/-- Positive density recovers the divergence of the literal weighted field. -/
theorem rho_mul_weightedDivergence (ρ : E → ℝ) (V : E → E)
    (hρpos : ∀ x, 0 < ρ x) (x : E) :
    ρ x * weightedDivergence ρ V x = divergence (fun y => ρ y • V y) x := by
  unfold weightedDivergence
  rw [← mul_assoc, mul_inv_cancel₀ (hρpos x).ne', one_mul]

/-- The actual positive C1 density and compactly supported C1 field give
zero total weighted divergence against the literal density times basis Haar. -/
theorem integral_weightedDivergence_eq_zero (e : Module.Basis ι ℝ E)
    (ρ : E → ℝ) (V : E → E) (hρ : ContDiff ℝ 1 ρ) (hV : ContDiff ℝ 1 V)
    (hcomp : HasCompactSupport V) (hρpos : ∀ x, 0 < ρ x) :
    (∫ x, ρ x * weightedDivergence ρ V x ∂e.addHaar) = 0 := by
  have h := integral_divergence_eq_zero e (fun x => ρ x • V x) (hρ.smul hV) hcomp.smul_left
  simpa only [rho_mul_weightedDivergence ρ V hρpos] using h

/-- Genuine weighted integration by parts, proved from the actual product
field rho times V. No weighted IBP or density derivative profile is assumed. -/
theorem weighted_integration_by_parts (e : Module.Basis ι ℝ E)
    (ρ f : E → ℝ) (V : E → E) (hρ : ContDiff ℝ 1 ρ) (hf : ContDiff ℝ 1 f)
    (hV : ContDiff ℝ 1 V) (hcomp : HasCompactSupport V) (hρpos : ∀ x, 0 < ρ x) :
    (∫ x, ρ x * f x * weightedDivergence ρ V x ∂e.addHaar) =
      -(∫ x, ρ x * fderiv ℝ f x (V x) ∂e.addHaar) := by
  have h := integral_mul_divergence_eq_neg_fderiv_apply e f (fun x => ρ x • V x)
    hf (hρ.smul hV) hcomp.smul_left
  have hleft (x : E) : ρ x * f x * weightedDivergence ρ V x =
      f x * divergence (fun y => ρ y • V y) x := by
    calc
      _ = f x * (ρ x * weightedDivergence ρ V x) := by ring
      _ = _ := congrArg (fun t => f x * t) (rho_mul_weightedDivergence ρ V hρpos x)
  have hright (x : E) : fderiv ℝ f x (ρ x • V x) = ρ x * fderiv ℝ f x (V x) := by
    rw [map_smul, smul_eq_mul]
  calc
    _ = ∫ x, f x * divergence (fun y => ρ y • V y) x ∂e.addHaar :=
      integral_congr_ae (Eventually.of_forall hleft)
    _ = -(∫ x, fderiv ℝ f x (ρ x • V x) ∂e.addHaar) := h
    _ = _ := congrArg Neg.neg (integral_congr_ae (Eventually.of_forall hright))

end NumStability.Analysis.Geometry.EuclideanWeightedDivergence
