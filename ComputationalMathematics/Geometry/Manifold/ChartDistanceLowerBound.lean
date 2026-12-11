import ComputationalMathematics.Geometry.Manifold.ChartDistancePathControl
import ComputationalMathematics.Analysis.Geometry.FrozenGramChordIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual frozen-chart lower distance control

The coordinate curve is the existing chart followed by the existing finite
basis equivalence. Its genuine C1 regularity, actual derivative/readout and
actual supplied-metric speed are derived by the manifold chain rule. The
scalar-dual frozen-chord integral bound is applied to that actual derivative;
its continuous velocity and integrability are proved, not supplied as a
length profile. Frozen comparison bounds the resulting literal integrand.
The actual no-escape and near-minimizing C1 path producers then give a sharp
local canonical-distance lower bound for every 0<epsilon<1. No normal chart,
confinement, distance asymptotic or minimizing-geodesic oracle is an input.
Original E/model/atlas/tangent norms are retained. The metric-induced fiber
structure below is scoped only to actual path length/norm, as in the checked
canonical-distance construction. Empty finite bases and zero chords remain
included. Smooth minimizing regularity is a later obligation.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal Matrix BigOperators Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.ChartDistanceLowerBound

open NumStability.Analysis.Geometry.CompactMetricEllipsoids
open NumStability.Analysis.Geometry.FrozenGramChordIntegral
open BasisChartCoordinates ChartTangentFieldTransport
open FrozenMetricGramComparison ChartDistancePathControl CanonicalRiemannianDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Actual coordinates of a genuine manifold curve, with the original atlas. -/
def curveCoordinates (e : Module.Basis ι ℝ E) (a : M) (γ : ℝ → M) (t : ℝ) : ι → ℝ :=
  e.equivFunL ((chartAt E a) (γ t))

set_option backward.isDefEq.respectTransparency false in
/-- The actual coordinate curve is C1 on the actual open time set where the
curve is in the actual chart source. -/
theorem curveCoordinates_contDiffOn (e : Module.Basis ι ℝ E) (a : M)
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ) :
    ContDiffOn ℝ 1 (curveCoordinates e a γ) (γ ⁻¹' (chartAt E a).source) := by
  have hc : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 (chartAt E a)
      (chartAt E a).source :=
    contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := 1)
  have hcomp := hc.comp hγ.contMDiffOn (fun t ht => ht)
  have he : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ι → ℝ)) 1 e.equivFunL :=
    e.equivFunL.contDiff.contMDiff
  simpa only [curveCoordinates, Function.comp_apply] using!
    (he.comp_contMDiffOn hcomp).contDiffOn

set_option backward.isDefEq.respectTransparency false in
/-- The actual coordinate derivative is the actual finite-basis readout of
actual manifold velocity. No velocity/profile identity is assumed. -/
theorem curveCoordinates_deriv (e : Module.Basis ι ℝ E) (a : M)
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ) (t : ℝ)
    (ht : γ t ∈ (chartAt E a).source) :
    deriv (curveCoordinates e a γ) t =
      basisReadout e a (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)) := by
  have hchart : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a) (γ t) :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) (chart_mem_atlas E a) ht
  have hγdiff := hγ.mdifferentiable one_ne_zero t
  have hβ := hchart.comp t hγdiff
  have he : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, ι → ℝ)) e.equivFunL
      (((chartAt E a) ∘ γ) t) :=
    mdifferentiableAt_iff_differentiableAt.mpr
      e.equivFunL.toContinuousLinearMap.differentiableAt
  have hlin : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ι → ℝ)) e.equivFunL
      (((chartAt E a) ∘ γ) t) = e.equivFunL.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact e.equivFunL.toContinuousLinearMap.fderiv
  calc
    _ = mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ι → ℝ))
        (e.equivFunL ∘ ((chartAt E a) ∘ γ)) t (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      rfl
    _ = (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ι → ℝ)) e.equivFunL
        (((chartAt E a) ∘ γ) t))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ((chartAt E a) ∘ γ) t (1 : ℝ)) :=
      mfderiv_comp_apply (E := ℝ) (E' := E) (E'' := ι → ℝ)
        (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ι → ℝ)) t he hβ 1
    _ = e.equivFunL ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a) (γ t))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))) := by
      rw [mfderiv_comp_apply (E := ℝ) (E' := E) (E'' := E)
        (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) t hchart hγdiff 1,
        hlin]
      rfl
    _ = _ := by rw [← chartReadout_eq_mfderiv a (γ t) ht]; rfl

variable [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- The actual metric norm of actual manifold velocity is the literal actual
coordinate Gram square-root speed. -/
theorem curveCoordinates_pathNorm (e : Module.Basis ι ℝ E) (a : M)
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ) (t : ℝ)
    (ht : γ t ∈ (chartAt E a).source) :
    letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
      ⟨g.toRiemannianMetric⟩
    ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)‖ =
      gramNorm (basisCoordinateMetric g e a) (curveCoordinates e a γ t)
        (deriv (curveCoordinates e a γ) t) := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  rw [norm_eq_sqrt_real_inner]
  apply congrArg Real.sqrt
  change g.inner (γ t) _ _ = _
  rw [metric_pairing_basisCoordinates g e a (γ t) ht,
    ← curveCoordinates_deriv e a γ hγ t ht]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Genuine C1 coordinate derivatives and the scalar FTC prove the actual
frozen-chord lower bound on the literal path length of a confined path.
The next theorem derives the confinement and comparison from actual g. -/
theorem frozenChord_le_pathLength (e : Module.Basis ι ℝ E) (a : M)
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt E a).source)
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a) (C : ℝ) (hC : 0 ≤ C)
    (hcomp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ι → ℝ,
      C * gramNorm (basisCoordinateMetric g e a) x v ≤
        gramNorm (basisCoordinateMetric g e a) (curveCoordinates e a γ t) v) :
    ENNReal.ofReal (C * gramNorm (basisCoordinateMetric g e a) x
      (curveCoordinates e a γ 1 - curveCoordinates e a γ 0)) ≤
      canonicalPathELength g γ 0 1 := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  let q := curveCoordinates e a γ
  let A := basisCoordinateMetric g e a x
  let f : ℝ → ℝ := fun t => Real.sqrt (deriv q t ⬝ᵥ (A *ᵥ deriv q t))
  let T := γ ⁻¹' (chartAt E a).source
  have hT : IsOpen T := (chartAt E a).open_source.preimage hγ.continuous
  have hq : ContDiffOn ℝ 1 q T := curveCoordinates_contDiffOn e a γ hγ
  have hqderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt q (deriv q t) t :=
    ((hq t (hmem t ht)).contDiffAt (hT.mem_nhds (hmem t ht))).differentiableAt
      (by simp) |>.hasDerivAt
  have hv : ContinuousOn (deriv q) (Icc (0 : ℝ) 1) :=
    (hq.continuousOn_deriv_of_isOpen hT le_rfl).mono hmem
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) := by
    have hvcoord (i : ι) : ContinuousOn (fun t => deriv q t i) (Icc (0 : ℝ) 1) :=
      (continuous_apply i).comp_continuousOn hv
    have hp : ContinuousOn
        (fun t => ∑ i, ∑ j, deriv q t i * A i j * deriv q t j) (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ (fun i _ =>
        continuousOn_finsetSum Finset.univ (fun j _ =>
          ((hvcoord i).mul (continuousOn_const (c := A i j))).mul (hvcoord j)))
    have hp' : ContinuousOn (fun t => deriv q t ⬝ᵥ (A *ᵥ deriv q t)) (Icc (0 : ℝ) 1) := by
      simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hp
    exact hp'.sqrt
  have hc := frozen_chord_le_integral A (basisCoordinateMetric_posDef g e a x hx)
    zero_le_one hqderiv hv
  have hscaled : ContinuousOn (fun t => C * f t) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hf
  have hconv : ENNReal.ofReal (C * ∫ t in (0 : ℝ)..1, f t) =
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (C * f t) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal hscaled.integrableOn_Icc
      (Filter.Eventually.of_forall (fun t => mul_nonneg hC (Real.sqrt_nonneg _)))
  calc
    _ ≤ ENNReal.ofReal (C * ∫ t in (0 : ℝ)..1, f t) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc hC)
    _ = _ := hconv
    _ ≤ canonicalPathELength g γ 0 1 := by
      change _ ≤ Manifold.pathELength (𝓘(ℝ, E)) γ 0 1
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      rw [← ofReal_norm, curveCoordinates_pathNorm g e a γ hγ t (hmem t ht)]
      exact ENNReal.ofReal_le_ofReal (hcomp t ht (deriv q t))

section ActualDistance
variable [T3Space M] [PreconnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual point and actual basis chart admit the sharp lower distance
comparison, with the frozen metric at that point. Both local comparison and
all confined near-minimizers are DERIVED from actual g and its actual path
infimum; no confinement or geodesic callback is a hypothesis. -/
theorem exists_chart_distance_lower (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ r > (0 : ℝ), ∀ y : M, canonicalEDist g p y < ENNReal.ofReal r →
      y ∈ (chartAt E a).source ∧
      ENNReal.ofReal ((1 - ε) * gramNorm (basisCoordinateMetric g e a)
        (e.equivFunL ((chartAt E a) p))
        (e.equivFunL ((chartAt E a) y) - e.equivFunL ((chartAt E a) p))) ≤
          canonicalEDist g p y := by
  let : MetricSpace M := canonicalMetricSpace g
  let x := e.equivFunL ((chartAt E a) p)
  have hx : x ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  obtain ⟨U, hU, hxU, hUS, hcomp⟩ := exists_basisMetric_open_comparison g e a x hx ε hε
  let c : M → (ι → ℝ) := fun q => e.equivFunL ((chartAt E a) q)
  let S : Set M := (chartAt E a).source ∩ c ⁻¹' U
  have hc : ContinuousAt c p := e.equivFunL.continuous.continuousAt.comp
    ((chartAt E a).continuousOn.continuousAt ((chartAt E a).open_source.mem_nhds hp))
  have hS : S ∈ 𝓝 p := Filter.inter_mem ((chartAt E a).open_source.mem_nhds hp)
    (hc.preimage_mem_nhds (hU.mem_nhds hxU))
  obtain ⟨r, hr, hnear⟩ := exists_near_minimizers_in_neighborhood g p S hS
  refine ⟨r, hr, fun y hy => ?_⟩
  let K := ENNReal.ofReal ((1 - ε) * gramNorm (basisCoordinateMetric g e a) x (c y - x))
  have hbound (γ : ℝ → M) (h₀ : γ 0 = p) (h₁ : γ 1 = y)
      (hγ : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ)
      (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) :
      K ≤ canonicalPathELength g γ 0 1 := by
    have h := frozenChord_le_pathLength g e a γ hγ (fun t ht => (hmem t ht).1)
      x hx (1 - ε) (sub_nonneg.mpr hε1.le)
      (fun t ht v => (hcomp (c (γ t)) (hmem t ht).2 v).1)
    simpa only [curveCoordinates, h₀, h₁, K, x, c] using h
  obtain ⟨γ, h₀, h₁, hγ, hlen, hmem⟩ := hnear y (ENNReal.ofReal r) hy le_rfl
  have hychart : y ∈ (chartAt E a).source := by
    simpa only [h₁] using (hmem 1 (right_mem_Icc.mpr zero_le_one)).1
  refine ⟨hychart, ?_⟩
  have hKr : K < ENNReal.ofReal r := (hbound γ h₀ h₁ hγ hmem).trans_lt hlen
  apply le_of_forall_gt (fun ρ hρ => ?_)
  by_cases hρr : ρ ≤ ENNReal.ofReal r
  · obtain ⟨η, hη₀, hη₁, hη, hηlen, hηmem⟩ := hnear y ρ hρ hρr
    exact (hbound η hη₀ hη₁ hη hηmem).trans_lt hηlen
  · exact hKr.trans (lt_of_not_ge hρr)

end ActualDistance
end NumStability.Geometry.Manifold.ChartDistanceLowerBound
