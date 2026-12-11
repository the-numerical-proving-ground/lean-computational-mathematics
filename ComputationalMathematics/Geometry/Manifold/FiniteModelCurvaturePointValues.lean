import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianCurvature
import ComputationalMathematics.Analysis.Geometry.CoordinateCurvaturePointValues

/-!
# Actual tangent point values of the canonical metric curvature

The genuine actual atlas curvature identity
and proved coordinate point-value theorem imply actual extension independence.
On a Hausdorff manifold, actual bump-based global smooth sections provide
extensions of every actual tangent value. Evaluating the actual canonical
connection curvature on these extensions defines the genuine fiber value,
and every smooth-field curvature is proved equal to it. No tensor/profile,
extension oracle, replacement tangent norm or new charted-space is assumed.
All finite original real model dimensions including zero are retained.
Trilinear bundling and basis-independent Ricci trace remain subsequent leaves.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelCurvaturePointValues

open FiniteModelRiemannianCurvature RiemannianConnectionUniqueness
open ChartGramTransition ChartTangentFieldTransport BasisChartCoordinates BasisConnectionLaws
open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.CoordinateCurvature
open NumStability.Analysis.Geometry.CoordinateCurvaturePointValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- The true any-basis atlas formula depends only on the actual readout
values, by the proved coordinate point-value theorem, not an assumed tensor. -/
theorem riemannianCurvature_basisReadout_eq_const
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (U V W : SmoothTangentField (𝓘(ℝ, E)) M) :
    basisReadout e a p (riemannianCurvature g U V W p) =
      coordinateCurvature (basisCoordinateMetric g e a)
        (fun _ => basisReadout e a p (U p)) (fun _ => basisReadout e a p (V p))
        (fun _ => basisReadout e a p (W p)) (e.equivFunL ((chartAt E a) p)) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  rw [riemannianCurvature_basisReadout g e a p hp U V W,
    coordinateCurvature_eq_const (basisCoordinateMetric g e a) (basisChartTarget e a)
      (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
      (fun z hz => basisCoordinateMetric_posDef g e a z hz)
      (basisCoordinateField e a U) (basisCoordinateField e a V) (basisCoordinateField e a W)
      (basisCoordinateField_contDiffOn e a U U.contMDiff.contMDiffOn)
      (basisCoordinateField_contDiffOn e a V V.contMDiff.contMDiffOn)
      (basisCoordinateField_contDiffOn e a W W.contMDiff.contMDiffOn)
      (e.equivFunL ((chartAt E a) p)) hz,
    basisCoordinateField_at_chart e a p hp U, basisCoordinateField_at_chart e a p hp V,
    basisCoordinateField_at_chart e a p hp W]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
private theorem basisReadout_injective
    {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) : Function.Injective (basisReadout e a p) := by
  intro x y h
  have hr : chartReadout (E := E) a p x = chartReadout (E := E) a p y := e.equivFunL.injective h
  have h' := congrArg (inverseChartDerivative (E := E) a p) hr
  simpa only [inverseChartDerivative_chartReadout a p hp] using h'

set_option backward.isDefEq.respectTransparency false in
/-- Actual canonical connection curvature on genuine smooth fields depends
only on their three actual tangent values at the point. -/
theorem riemannianCurvature_eq_of_values (p : M)
    (U V W U' V' W' : SmoothTangentField (𝓘(ℝ, E)) M)
    (hU : U p = U' p) (hV : V p = V' p) (hW : W p = W' p) :
    riemannianCurvature g U V W p = riemannianCurvature g U' V' W' p := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  apply basisReadout_injective e p p hp
  rw [riemannianCurvature_basisReadout_eq_const g e p p hp U V W,
    riemannianCurvature_basisReadout_eq_const g e p p hp U' V' W', hU, hV, hW]

section Extensions
variable [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Choose an actual globally smooth tangent section through an actual
tangent value, using the proved bump-and-chart-lift construction. -/
def smoothExtension (p : M) (v : TangentSpace (𝓘(ℝ, E)) p) :
    SmoothTangentField (𝓘(ℝ, E)) M :=
  Classical.choose (exists_smoothTangentField_value (E := E) (M := M) p (v : E))

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem smoothExtension_apply (p : M) (v : TangentSpace (𝓘(ℝ, E)) p) :
    smoothExtension p v p = v :=
  Classical.choose_spec (exists_smoothTangentField_value (E := E) (M := M) p (v : E))

/-- Genuine tangent-fiber curvature: evaluate the actual canonical connection
curvature on actual globally smooth extensions of the three tangent values. -/
def curvatureAt (p : M) (u v w : TangentSpace (𝓘(ℝ, E)) p) : TangentSpace (𝓘(ℝ, E)) p :=
  riemannianCurvature g (smoothExtension p u) (smoothExtension p v) (smoothExtension p w) p

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth-field curvature equals the actual fiber value; all
dependence on the chosen smooth extensions is discharged by the proved law. -/
theorem riemannianCurvature_eq_curvatureAt
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    riemannianCurvature g U V W p = curvatureAt g p (U p) (V p) (W p) :=
  riemannianCurvature_eq_of_values g p U V W
    (smoothExtension p (U p)) (smoothExtension p (V p)) (smoothExtension p (W p))
    (smoothExtension_apply p (U p)).symm (smoothExtension_apply p (V p)).symm
    (smoothExtension_apply p (W p)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Every actual finite basis/chart reads the same genuine fiber curvature
as the true coordinate curvature on its three constant readout values. -/
theorem curvatureAt_basisReadout
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    basisReadout e a p (curvatureAt g p u v w) =
      coordinateCurvature (basisCoordinateMetric g e a)
        (fun _ => basisReadout e a p u) (fun _ => basisReadout e a p v)
        (fun _ => basisReadout e a p w) (e.equivFunL ((chartAt E a) p)) := by
  change basisReadout e a p
    (riemannianCurvature g (smoothExtension p u) (smoothExtension p v) (smoothExtension p w) p) = _
  rw [riemannianCurvature_basisReadout_eq_const g e a p hp,
    smoothExtension_apply, smoothExtension_apply, smoothExtension_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The genuine fiber curvature vanishes on a repeated first tangent value. -/
theorem curvatureAt_self (p : M) (u w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p u u w = 0 := by
  exact congrArg (fun F : SmoothTangentField (𝓘(ℝ, E)) M => F p)
    (riemannianCurvature_self g (smoothExtension p u) (smoothExtension p w))

set_option backward.isDefEq.respectTransparency false in
/-- Genuine first-pair alternation on actual tangent values. -/
theorem curvatureAt_swap (p : M) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p u v w = -curvatureAt g p v u w := by
  exact congrArg (fun F : SmoothTangentField (𝓘(ℝ, E)) M => F p)
    (riemannianCurvature_swap g (smoothExtension p u) (smoothExtension p v) (smoothExtension p w))

set_option backward.isDefEq.respectTransparency false in
/-- The actual supplied metric is skew in the final pair of the actual
tangent-fiber curvature, inherited from the proved actual connection theorem. -/
theorem curvatureAt_metric_skew (p : M) (u v w z : TangentSpace (𝓘(ℝ, E)) p) :
    g.inner p (curvatureAt g p u v w) z + g.inner p w (curvatureAt g p u v z) = 0 := by
  have h := riemannianCurvature_metric_skew g
    (smoothExtension p u) (smoothExtension p v) (smoothExtension p w) (smoothExtension p z) p
  simpa only [smoothExtension_apply, curvatureAt] using h

set_option backward.isDefEq.respectTransparency false in
/-- Genuine fiber curvature paired against its repeated final value is zero. -/
theorem curvatureAt_metric_self (p : M) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    g.inner p (curvatureAt g p u v w) w = 0 := by
  have h := riemannianCurvature_metric_self g (smoothExtension p u) (smoothExtension p v)
    (smoothExtension p w) p
  simpa only [smoothExtension_apply, curvatureAt] using h

end Extensions
end NumStability.Geometry.Manifold.FiniteModelCurvaturePointValues
