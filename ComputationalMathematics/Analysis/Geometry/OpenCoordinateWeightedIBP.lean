import ComputationalMathematics.Analysis.Geometry.EuclideanWeightedDivergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted integration by parts on an actual open coordinate domain

The density and scalar test function
are only C1 on the given open set. The actual global compactly supported field
has topological support inside that set. Actual products rho times V and
f times rho times V are proved globally C1 by locality and the actual zero
germ outside the field support. No global smooth or positive extension of
rho or f is assumed. The measure is literally restricted basis Haar with
density ENNReal.ofReal rho. Integrability and IBP are conclusions, including
all finite-dimensional endpoints and the original norm/basis normalization.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Measure Filter Set
open scoped Topology BigOperators

namespace NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP

open EuclideanWeightedDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Actual support locality supplies a globally C1 product, even when the
scalar factor is only C1 on the open coordinate domain. -/
theorem contDiff_smul_of_tsupport_subset (S : Set E) (hS : IsOpen S)
    (ρ : E → ℝ) (V : E → E) (hρ : ContDiffOn ℝ 1 ρ S)
    (hV : ContDiff ℝ 1 V) (hsub : tsupport V ⊆ S) :
    ContDiff ℝ 1 (fun x => ρ x • V x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport V
  · exact (hρ.contDiffAt (hS.mem_nhds (hsub hx))).smul hV.contDiffAt
  · have hzero : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hprod : (fun y => ρ y • V y) =ᶠ[𝓝 x] (fun _ => (0 : E)) := by
      filter_upwards [hzero] with y hy
      simp only [hy, Pi.zero_apply, smul_zero]
    exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (0 : E)) x).congr_of_eventuallyEq hprod

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- The literal local coordinate measure; values of rho outside S do not
impose a global regularity or positivity premise. -/
def localCoordinateMeasure (e : Module.Basis ι ℝ E) (S : Set E) (ρ : E → ℝ) : Measure E :=
  (e.addHaar.restrict S).withDensity (fun x => ENNReal.ofReal (ρ x))

omit [FiniteDimensional ℝ E] in
/-- Restricted almost-everywhere measurability suffices for the exact density
integral formula. Regularity and nonnegativity are needed only on S. -/
theorem integral_localCoordinateMeasure (e : Module.Basis ι ℝ E)
    (S : Set E) (hS : IsOpen S) (ρ g : E → ℝ)
    (hρ : ContinuousOn ρ S) (hρnonneg : ∀ x ∈ S, 0 ≤ ρ x) :
    (∫ x, g x ∂localCoordinateMeasure e S ρ) =
      (∫ x in S, ρ x * g x ∂e.addHaar) := by
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (e.addHaar.restrict S) :=
    (hρ.aemeasurable hS.measurableSet).ennreal_ofReal
  have h := integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall (fun _x => ENNReal.ofReal_lt_top)) g
  change (∫ x, g x ∂localCoordinateMeasure e S ρ) = _ at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (hρnonneg x hx), smul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- The actual local weighted integrability criterion follows from the
literal withDensity measure, without global measurability of rho. -/
theorem integrable_localCoordinateMeasure_iff (e : Module.Basis ι ℝ E)
    (S : Set E) (hS : IsOpen S) (ρ g : E → ℝ)
    (hρ : ContinuousOn ρ S) (hρnonneg : ∀ x ∈ S, 0 ≤ ρ x) :
    Integrable g (localCoordinateMeasure e S ρ) ↔
      IntegrableOn (fun x => ρ x * g x) S e.addHaar := by
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (e.addHaar.restrict S) :=
    (hρ.aemeasurable hS.measurableSet).ennreal_ofReal
  have h := integrable_withDensity_iff_integrable_smul₀' hmeas
    (Eventually.of_forall (fun _x => ENNReal.ofReal_lt_top)) (g := g)
  change Integrable g (localCoordinateMeasure e S ρ) ↔ _ at h
  refine h.trans (integrable_congr ?_)
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (hρnonneg x hx), smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem divergence_regular (W : E → E) (hW : ContDiff ℝ 1 W)
    (hcomp : HasCompactSupport W) :
    Continuous (divergence W) ∧ HasCompactSupport (divergence W) ∧
      tsupport (divergence W) ⊆ tsupport W := by
  let tr : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
  have htr : Continuous (fun L : E →L[ℝ] E => LinearMap.trace ℝ E L.toLinearMap) :=
    tr.continuous_of_finiteDimensional
  have hz : (fun L : E →L[ℝ] E => LinearMap.trace ℝ E L.toLinearMap) 0 = 0 := by
    simp only [ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hsub : tsupport (divergence W) ⊆ tsupport W :=
    (tsupport_comp_subset (g := fun L : E →L[ℝ] E => LinearMap.trace ℝ E L.toLinearMap)
      hz (fderiv ℝ W)).trans (tsupport_fderiv_subset ℝ)
  exact ⟨htr.comp (hW.continuous_fderiv one_ne_zero), (hcomp.fderiv ℝ).comp_left hz, hsub⟩

omit [FiniteDimensional ℝ E] in
private theorem integrable_mul_local_scalar (e : Module.Basis ι ℝ E)
    (S : Set E) (hS : IsOpen S) (f D : E → ℝ) (hf : ContinuousOn f S)
    (hD : Continuous D) (hcomp : HasCompactSupport D) (hsub : tsupport D ⊆ S) :
    Integrable (fun x => f x * D x) e.addHaar := by
  have hcontinuous : Continuous (fun x => f x * D x) := by
    apply continuous_of_tsupport
    intro x hx
    have hxS : x ∈ S := hsub (tsupport_mul_subset_right hx)
    exact (hf.continuousAt (hS.mem_nhds hxS)).mul hD.continuousAt
  exact hcontinuous.integrable_of_hasCompactSupport hcomp.mul_left

omit [MeasurableSpace E] [BorelSpace E] in
private theorem rho_mul_weighted_of_mem (S : Set E) (ρ : E → ℝ) (V : E → E)
    (hρpos : ∀ x ∈ S, 0 < ρ x) (x : E) (hx : x ∈ S) :
    ρ x * weightedDivergence ρ V x = divergence (fun y => ρ y • V y) x := by
  unfold weightedDivergence
  rw [← mul_assoc, mul_inv_cancel₀ (hρpos x hx).ne', one_mul]

/-- Actual local regularity and field support prove integrability and zero
weighted divergence for the literal restricted-density coordinate measure. -/
theorem local_integral_weightedDivergence_eq_zero (e : Module.Basis ι ℝ E)
    (S : Set E) (hS : IsOpen S) (ρ : E → ℝ) (V : E → E)
    (hρ : ContDiffOn ℝ 1 ρ S) (hρpos : ∀ x ∈ S, 0 < ρ x)
    (hV : ContDiff ℝ 1 V) (hcomp : HasCompactSupport V) (hsub : tsupport V ⊆ S) :
    Integrable (weightedDivergence ρ V) (localCoordinateMeasure e S ρ) ∧
      (∫ x, weightedDivergence ρ V x ∂localCoordinateMeasure e S ρ) = 0 := by
  let W : E → E := fun x => ρ x • V x
  have hW : ContDiff ℝ 1 W := contDiff_smul_of_tsupport_subset S hS ρ V hρ hV hsub
  have hWcomp : HasCompactSupport W := hcomp.smul_left
  obtain ⟨hDcont, hDcomp, hDsupp⟩ := divergence_regular W hW hWcomp
  have hDs : tsupport (divergence W) ⊆ S :=
    hDsupp.trans ((tsupport_smul_subset_right ρ V).trans hsub)
  have hID : Integrable (divergence W) e.addHaar :=
    hDcont.integrable_of_hasCompactSupport hDcomp
  have hae : (fun x => ρ x * weightedDivergence ρ V x) =ᵐ[e.addHaar.restrict S] divergence W := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact rho_mul_weighted_of_mem S ρ V hρpos x hx
  refine ⟨(integrable_localCoordinateMeasure_iff e S hS ρ (weightedDivergence ρ V)
    hρ.continuousOn (fun x hx => (hρpos x hx).le)).mpr
      (hID.integrableOn.congr hae.symm), ?_⟩
  calc
    _ = ∫ x in S, ρ x * weightedDivergence ρ V x ∂e.addHaar :=
      integral_localCoordinateMeasure e S hS ρ (weightedDivergence ρ V)
        hρ.continuousOn (fun x hx => (hρpos x hx).le)
    _ = ∫ x in S, divergence W x ∂e.addHaar := integral_congr_ae hae
    _ = ∫ x, divergence W x ∂e.addHaar :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hxD => hx (hDs hxD)))
    _ = 0 := integral_divergence_eq_zero e W hW hWcomp

/-- Local weighted IBP with no global smooth/positive extension premise.
Both coordinate-measure integrability statements are genuine conclusions. -/
theorem local_weighted_integration_by_parts (e : Module.Basis ι ℝ E)
    (S : Set E) (hS : IsOpen S) (ρ f : E → ℝ) (V : E → E)
    (hρ : ContDiffOn ℝ 1 ρ S) (hf : ContDiffOn ℝ 1 f S)
    (hρpos : ∀ x ∈ S, 0 < ρ x) (hV : ContDiff ℝ 1 V)
    (hcomp : HasCompactSupport V) (hsub : tsupport V ⊆ S) :
    Integrable (fun x => f x * weightedDivergence ρ V x) (localCoordinateMeasure e S ρ) ∧
      Integrable (fun x => fderiv ℝ f x (V x)) (localCoordinateMeasure e S ρ) ∧
      (∫ x, f x * weightedDivergence ρ V x ∂localCoordinateMeasure e S ρ) =
        -(∫ x, fderiv ℝ f x (V x) ∂localCoordinateMeasure e S ρ) := by
  let W : E → E := fun x => ρ x • V x
  let F : E → E := fun x => f x • W x
  have hW : ContDiff ℝ 1 W := contDiff_smul_of_tsupport_subset S hS ρ V hρ hV hsub
  have hWcomp : HasCompactSupport W := hcomp.smul_left
  have hWs : tsupport W ⊆ S := (tsupport_smul_subset_right ρ V).trans hsub
  have hF : ContDiff ℝ 1 F := contDiff_smul_of_tsupport_subset S hS f W hf hW hWs
  have hFcomp : HasCompactSupport F := hWcomp.smul_left
  obtain ⟨hDcont, hDcomp, hDsupp⟩ := divergence_regular W hW hWcomp
  obtain ⟨hFcont, hFdivcomp, hFdivsupp⟩ := divergence_regular F hF hFcomp
  have hDs : tsupport (divergence W) ⊆ S := hDsupp.trans hWs
  have hFs : tsupport (divergence F) ⊆ S :=
    hFdivsupp.trans ((tsupport_smul_subset_right f W).trans hWs)
  have hIfD : Integrable (fun x => f x * divergence W x) e.addHaar :=
    integrable_mul_local_scalar e S hS f (divergence W) hf.continuousOn hDcont hDcomp hDs
  have hIFdiv : Integrable (divergence F) e.addHaar :=
    hFcont.integrable_of_hasCompactSupport hFdivcomp
  have hp (x : E) (hx : x ∈ S) :
      divergence F x = f x * divergence W x + ρ x * fderiv ℝ f x (V x) := by
    have h := divergence_smul f W x (hf.contDiffAt (hS.mem_nhds hx)).differentiableAt_one
      (hW.differentiable_one x)
    simpa only [F, W, map_smul, smul_eq_mul] using h
  have hleftae : (fun x => ρ x * (f x * weightedDivergence ρ V x)) =ᵐ[e.addHaar.restrict S]
      (fun x => f x * divergence W x) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    calc
      _ = f x * (ρ x * weightedDivergence ρ V x) := by ring
      _ = _ := congrArg (fun t => f x * t) (rho_mul_weighted_of_mem S ρ V hρpos x hx)
  have hrightae : (fun x => ρ x * fderiv ℝ f x (V x)) =ᵐ[e.addHaar.restrict S]
      (fun x => divergence F x - f x * divergence W x) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    linarith only [hp x hx]
  have hIright : IntegrableOn (fun x => ρ x * fderiv ℝ f x (V x)) S e.addHaar :=
    (hIFdiv.sub hIfD).integrableOn.congr hrightae.symm
  have hzero : (∫ x in S, divergence F x ∂e.addHaar) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun hxF => hx (hFs hxF)))]
    exact integral_divergence_eq_zero e F hF hFcomp
  have hsum : (∫ x in S, f x * divergence W x ∂e.addHaar) +
      (∫ x in S, ρ x * fderiv ℝ f x (V x) ∂e.addHaar) = 0 := by
    calc
      _ = ∫ x in S, f x * divergence W x + ρ x * fderiv ℝ f x (V x) ∂e.addHaar :=
        (integral_add hIfD.integrableOn hIright).symm
      _ = ∫ x in S, divergence F x ∂e.addHaar := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
        exact (hp x hx).symm
      _ = 0 := hzero
  refine ⟨(integrable_localCoordinateMeasure_iff e S hS ρ
      (fun x => f x * weightedDivergence ρ V x) hρ.continuousOn
        (fun x hx => (hρpos x hx).le)).mpr (hIfD.integrableOn.congr hleftae.symm),
    (integrable_localCoordinateMeasure_iff e S hS ρ
      (fun x => fderiv ℝ f x (V x)) hρ.continuousOn
        (fun x hx => (hρpos x hx).le)).mpr hIright, ?_⟩
  rw [integral_localCoordinateMeasure e S hS ρ (fun x => f x * weightedDivergence ρ V x)
      hρ.continuousOn (fun x hx => (hρpos x hx).le),
    integral_localCoordinateMeasure e S hS ρ (fun x => fderiv ℝ f x (V x))
      hρ.continuousOn (fun x hx => (hρpos x hx).le)]
  rw [integral_congr_ae hleftae]
  linarith only [hsum]

end NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP
