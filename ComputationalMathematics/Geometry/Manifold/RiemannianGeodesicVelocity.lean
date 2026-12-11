import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicEnergy
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Actual manifold derivative of the metric spray's inverse-chart curve

The actual inverse-chart chain rule and the actual coordinate
ODE position derivative identify the actual manifold curve derivative on 1
with the literal lifted velocity. The checked actual energy identity then
identifies actual metric squared speed and proves its constancy on genuine
solution intervals. The original model, tangent carrier, norm and atlas are
retained. No manifold velocity, geodesic, minimization or regularity callback
is supplied. Covariant acceleration, arclength and smooth minimizing-geodesic
regularity remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.RiemannianGeodesicVelocity

open NumStability.Analysis.Geometry.CoordinateKoszul
open RiemannianGeodesicSpray RiemannianGeodesicSmoothCurve RiemannianGeodesicEnergy
open BasisChartCoordinates ChartTangentFieldTransport ChartGramTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Genuine inverse-chart chain rule identifies the actual manifold
velocity from an actual coordinate position derivative, with no norm change. -/
theorem mfderiv_liftedCurve_of_position_hasDerivAt
    (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ)
    (ht : (α t).1 ∈ basisChartTarget e a)
    (hposition : HasDerivAt (fun s => (α s).1) (α t).2 t) :
    mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ) =
      liftedVelocity e a α t := by
  let β : ℝ → E := fun s => e.equivFunL.symm (α s).1
  have hβ : HasDerivAt β (e.equivFunL.symm (α t).2) t :=
    e.equivFunL.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hposition
  have hβone : (fderiv ℝ β t) (1 : ℝ) = e.equivFunL.symm (α t).2 := by
    have hvalue := congrArg (fun D : ℝ →L[ℝ] E => D (1 : ℝ)) hβ.hasFDerivAt.fderiv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using hvalue
  have htarget : β t ∈ (chartAt E a).target := ht
  have hsymm : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E))
      (chartAt E a).symm (β t) :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E a) htarget
  have hc : (chartAt E a) (liftedCurve e a α t) = β t :=
    (chartAt E a).right_inv htarget
  have hvelocity : liftedVelocity e a α t =
      inverseChartDerivative (E := E) a (liftedCurve e a α t)
        (e.equivFunL.symm (α t).2) := rfl
  change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ((chartAt E a).symm ∘ β) t (1 : ℝ) = _
  rw [mfderiv_comp_apply (E := ℝ) (E' := E) (E'' := E)
    (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) t
    hsymm hβ.differentiableAt.mdifferentiableAt (1 : ℝ), mfderiv_eq_fderiv]
  change (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a).symm (β t) : E →L[ℝ] E)
    ((fderiv ℝ β t) (1 : ℝ)) = liftedVelocity e a α t
  calc
    _ = (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a).symm (β t) : E →L[ℝ] E)
        (e.equivFunL.symm (α t).2) :=
      congrArg (fun v : E =>
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a).symm (β t) : E →L[ℝ] E) v) hβone
    _ = inverseChartDerivative (E := E) a (liftedCurve e a α t)
        (e.equivFunL.symm (α t).2) := by
      dsimp only [inverseChartDerivative]
      rw [hc]
      rfl
    _ = liftedVelocity e a α t := hvelocity.symm

variable [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric-derived spray's position equation discharges the
coordinate derivative premise and produces the true manifold velocity. -/
theorem mfderiv_liftedCurve_eq_liftedVelocity
    (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ)
    (ht : (α t).1 ∈ basisChartTarget e a)
    (hα : HasDerivAt α (geodesicSpray (basisCoordinateMetric g e a) (α t)) t) :
    mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ) =
      liftedVelocity e a α t :=
  mfderiv_liftedCurve_of_position_hasDerivAt e a α t ht
    (position_hasDerivAt (basisCoordinateMetric g e a) α t hα)

set_option backward.isDefEq.respectTransparency false in
/-- Squared speed of the ACTUAL manifold curve derivative equals the actual
coordinate metric energy, not merely an auxiliary velocity expression. -/
theorem actualMetric_speed_eq_energy
    (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ)
    (ht : (α t).1 ∈ basisChartTarget e a)
    (hα : HasDerivAt α (geodesicSpray (basisCoordinateMetric g e a) (α t)) t) :
    g.inner (liftedCurve e a α t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ)) =
      metricEnergy (basisCoordinateMetric g e a) α t := by
  rw [mfderiv_liftedCurve_eq_liftedVelocity g e a α t ht hα]
  exact (metricEnergy_eq_actualMetric g e a α t ht).symm

set_option backward.isDefEq.respectTransparency false in
/-- Genuine energy conservation now yields actual metric squared-speed
constancy of the actual smooth local spray curve on every actual interval. -/
theorem actualMetric_speed_eq_on_interval
    (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (l u : ℝ)
    (hmem : ∀ t ∈ Icc l u, (α t).1 ∈ basisChartTarget e a)
    (hα : ∀ t ∈ Icc l u,
      HasDerivAt α (geodesicSpray (basisCoordinateMetric g e a) (α t)) t)
    (s t : ℝ) (hs : s ∈ Icc l u) (ht : t ∈ Icc l u) :
    g.inner (liftedCurve e a α s)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) s (1 : ℝ))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) s (1 : ℝ)) =
    g.inner (liftedCurve e a α t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ)) := by
  rw [actualMetric_speed_eq_energy g e a α s (hmem s hs) (hα s hs),
    actualMetric_speed_eq_energy g e a α t (hmem t ht) (hα t ht)]
  exact metricEnergy_eq_on_interval (basisCoordinateMetric g e a) (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) α l u hmem hα s t hs ht

end NumStability.Geometry.Manifold.RiemannianGeodesicVelocity
