import ComputationalMathematics.Geometry.Manifold.FiniteModelCurvaturePointValues
import ComputationalMathematics.Analysis.Geometry.CoordinateCurvatureTensoriality

/-!
# Actual tangent-fiber trilinear curvature of the produced metric connection

The actual basis tangent readout is bundled as an algebraic linear equivalence, with the
actual inverse-chart derivative as inverse. The proved actual fiber curvature
coordinate identity and existing genuine coordinate tensor laws establish all
three real linear slots. A nested LinearMap then bundles the actual extension-
defined curvatureAt, with literal evaluation and actual connection bindings.
No replacement tangent norm, caller curvature/tensor/connection profile or new
manifold carrier is introduced. All finite original models including zero
retain their structures. Literal Ricci trace is a subsequent leaf.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelCurvatureTensor

open ChartGramTransition ChartTangentFieldTransport BasisChartCoordinates
open FiniteModelCurvaturePointValues
open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.CoordinateCurvature
open NumStability.Analysis.Geometry.CoordinateCurvatureTensoriality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Actual tangent coordinates, with no new norm or abstract replacement fiber. -/
def basisTangentEquiv {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) : TangentSpace (𝓘(ℝ, E)) p ≃ₗ[ℝ] (ι → ℝ) :=
  { e.equivFunL.toLinearMap.comp (chartReadout (E := E) a p).toLinearMap with
    invFun := fun z => inverseChartDerivative (E := E) a p (e.equivFunL.symm z)
    left_inv := by
      intro v
      change inverseChartDerivative (E := E) a p
        (e.equivFunL.symm (e.equivFunL (chartReadout (E := E) a p v))) = v
      rw [e.equivFunL.symm_apply_apply, inverseChartDerivative_chartReadout a p hp v]
    right_inv := by
      intro z
      change e.equivFunL (chartReadout (E := E) a p
        (inverseChartDerivative (E := E) a p (e.equivFunL.symm z))) = z
      rw [chartReadout_inverseChartDerivative a p hp, e.equivFunL.apply_symm_apply] }

@[simp] theorem basisTangentEquiv_apply {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℝ E) (a p : M) (hp : p ∈ (chartAt E a).source)
    (v : TangentSpace (𝓘(ℝ, E)) p) : basisTangentEquiv e a p hp v = basisReadout e a p v := rfl

@[simp] theorem basisTangentEquiv_symm_apply {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℝ E) (a p : M) (hp : p ∈ (chartAt E a).source) (z : ι → ℝ) :
    (basisTangentEquiv e a p hp).symm z = inverseChartDerivative (E := E) a p (e.equivFunL.symm z) := rfl

variable [FiniteDimensional ℝ E] [T2Space M]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual fiber curvature is additive in its first tangent slot. -/
theorem curvatureAt_add_first (p : M) (u v w u' : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p (u + u') v w = curvatureAt g p u v w + curvatureAt g p u' v w := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  apply (basisTangentEquiv e p p hp).injective
  rw [map_add]
  change basisReadout e p p (curvatureAt g p (u + u') v w) =
    basisReadout e p p (curvatureAt g p u v w) + basisReadout e p p (curvatureAt g p u' v w)
  rw [curvatureAt_basisReadout g e p p hp (u + u') v w,
    curvatureAt_basisReadout g e p p hp u v w,
    curvatureAt_basisReadout g e p p hp u' v w]
  have hfield : (fun _ : Fin (Module.finrank ℝ E) → ℝ => basisReadout e p p (u + u')) =
      (fun _ => basisReadout e p p u) + (fun _ => basisReadout e p p u') := by
    funext z
    exact (basisTangentEquiv e p p hp).map_add u u'
  rw [hfield]
  exact coordinateCurvature_add_first (basisCoordinateMetric g e p) (basisChartTarget e p)
    (basisChartTarget_isOpen e p) (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz)
    (fun _ => basisReadout e p p u) (fun _ => basisReadout e p p u') (fun _ => basisReadout e p p v) (fun _ => basisReadout e p p w)
    contDiffOn_const contDiffOn_const contDiffOn_const (e.equivFunL ((chartAt E p) p)) hz

set_option backward.isDefEq.respectTransparency false in
/-- Actual fiber curvature is homogeneous in its first tangent slot. -/
theorem curvatureAt_smul_first (p : M) (r : ℝ) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p (r • u) v w = r • curvatureAt g p u v w := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  apply (basisTangentEquiv e p p hp).injective
  rw [map_smul]
  change basisReadout e p p (curvatureAt g p (r • u) v w) =
    r • basisReadout e p p (curvatureAt g p u v w)
  rw [curvatureAt_basisReadout g e p p hp (r • u) v w,
    curvatureAt_basisReadout g e p p hp u v w]
  have hfield : (fun _ : Fin (Module.finrank ℝ E) → ℝ => basisReadout e p p (r • u)) =
      (fun z => (fun _ => r) z • (fun _ => basisReadout e p p u) z) := by
    funext z
    exact (basisTangentEquiv e p p hp).map_smul r u
  rw [hfield]
  exact coordinateCurvature_smul_function_first (basisCoordinateMetric g e p) (basisChartTarget e p)
    (basisChartTarget_isOpen e p) (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz) (fun _ => r)
    (fun _ => basisReadout e p p u) (fun _ => basisReadout e p p v) (fun _ => basisReadout e p p w)
    contDiffOn_const contDiffOn_const (e.equivFunL ((chartAt E p) p)) hz (differentiableAt_const r)

set_option backward.isDefEq.respectTransparency false in
/-- Actual fiber curvature is additive in its second tangent slot. -/
theorem curvatureAt_add_second (p : M) (u v w v' : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p u (v + v') w = curvatureAt g p u v w + curvatureAt g p u v' w := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  apply (basisTangentEquiv e p p hp).injective
  rw [map_add]
  change basisReadout e p p (curvatureAt g p u (v + v') w) =
    basisReadout e p p (curvatureAt g p u v w) + basisReadout e p p (curvatureAt g p u v' w)
  rw [curvatureAt_basisReadout g e p p hp u (v + v') w,
    curvatureAt_basisReadout g e p p hp u v w,
    curvatureAt_basisReadout g e p p hp u v' w]
  have hfield : (fun _ : Fin (Module.finrank ℝ E) → ℝ => basisReadout e p p (v + v')) =
      (fun _ => basisReadout e p p v) + (fun _ => basisReadout e p p v') := by
    funext z
    exact (basisTangentEquiv e p p hp).map_add v v'
  rw [hfield]
  exact coordinateCurvature_add_second (basisCoordinateMetric g e p) (basisChartTarget e p)
    (basisChartTarget_isOpen e p) (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz)
    (fun _ => basisReadout e p p u) (fun _ => basisReadout e p p v) (fun _ => basisReadout e p p v') (fun _ => basisReadout e p p w)
    contDiffOn_const contDiffOn_const contDiffOn_const (e.equivFunL ((chartAt E p) p)) hz

set_option backward.isDefEq.respectTransparency false in
/-- Actual fiber curvature is homogeneous in its second tangent slot. -/
theorem curvatureAt_smul_second (p : M) (r : ℝ) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p u (r • v) w = r • curvatureAt g p u v w := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  apply (basisTangentEquiv e p p hp).injective
  rw [map_smul]
  change basisReadout e p p (curvatureAt g p u (r • v) w) =
    r • basisReadout e p p (curvatureAt g p u v w)
  rw [curvatureAt_basisReadout g e p p hp u (r • v) w,
    curvatureAt_basisReadout g e p p hp u v w]
  have hfield : (fun _ : Fin (Module.finrank ℝ E) → ℝ => basisReadout e p p (r • v)) =
      (fun z => (fun _ => r) z • (fun _ => basisReadout e p p v) z) := by
    funext z
    exact (basisTangentEquiv e p p hp).map_smul r v
  rw [hfield]
  exact coordinateCurvature_smul_function_second (basisCoordinateMetric g e p) (basisChartTarget e p)
    (basisChartTarget_isOpen e p) (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz) (fun _ => r)
    (fun _ => basisReadout e p p u) (fun _ => basisReadout e p p v) (fun _ => basisReadout e p p w)
    contDiffOn_const contDiffOn_const (e.equivFunL ((chartAt E p) p)) hz (differentiableAt_const r)

set_option backward.isDefEq.respectTransparency false in
/-- Actual fiber curvature is additive in its third tangent slot. -/
theorem curvatureAt_add_third (p : M) (u v w w' : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p u v (w + w') = curvatureAt g p u v w + curvatureAt g p u v w' := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  apply (basisTangentEquiv e p p hp).injective
  rw [map_add]
  change basisReadout e p p (curvatureAt g p u v (w + w')) =
    basisReadout e p p (curvatureAt g p u v w) + basisReadout e p p (curvatureAt g p u v w')
  rw [curvatureAt_basisReadout g e p p hp u v (w + w'),
    curvatureAt_basisReadout g e p p hp u v w,
    curvatureAt_basisReadout g e p p hp u v w']
  have hfield : (fun _ : Fin (Module.finrank ℝ E) → ℝ => basisReadout e p p (w + w')) =
      (fun _ => basisReadout e p p w) + (fun _ => basisReadout e p p w') := by
    funext z
    exact (basisTangentEquiv e p p hp).map_add w w'
  rw [hfield]
  exact coordinateCurvature_add_third (basisCoordinateMetric g e p) (basisChartTarget e p)
    (basisChartTarget_isOpen e p) (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz)
    (fun _ => basisReadout e p p u) (fun _ => basisReadout e p p v) (fun _ => basisReadout e p p w) (fun _ => basisReadout e p p w')
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const (e.equivFunL ((chartAt E p) p)) hz

set_option backward.isDefEq.respectTransparency false in
/-- Actual fiber curvature is homogeneous in its third tangent slot. -/
theorem curvatureAt_smul_third (p : M) (r : ℝ) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p u v (r • w) = r • curvatureAt g p u v w := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  apply (basisTangentEquiv e p p hp).injective
  rw [map_smul]
  change basisReadout e p p (curvatureAt g p u v (r • w)) =
    r • basisReadout e p p (curvatureAt g p u v w)
  rw [curvatureAt_basisReadout g e p p hp u v (r • w),
    curvatureAt_basisReadout g e p p hp u v w]
  have hfield : (fun _ : Fin (Module.finrank ℝ E) → ℝ => basisReadout e p p (r • w)) =
      (fun z => (fun _ => r) z • (fun _ => basisReadout e p p w) z) := by
    funext z
    exact (basisTangentEquiv e p p hp).map_smul r w
  rw [hfield]
  exact coordinateCurvature_smul_function_third (basisCoordinateMetric g e p) (basisChartTarget e p)
    (basisChartTarget_isOpen e p) (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz) (fun _ => r)
    (fun _ => basisReadout e p p u) (fun _ => basisReadout e p p v) (fun _ => basisReadout e p p w)
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const (e.equivFunL ((chartAt E p) p)) hz

set_option backward.isDefEq.respectTransparency false in
/-- Actual extension-defined tangent-fiber curvature bundled in all three
real linear slots, with no norm installed on the tangent fiber. -/
def curvatureTrilinear (p : M) : TangentSpace (𝓘(ℝ, E)) p →ₗ[ℝ]
    TangentSpace (𝓘(ℝ, E)) p →ₗ[ℝ] TangentSpace (𝓘(ℝ, E)) p →ₗ[ℝ] TangentSpace (𝓘(ℝ, E)) p where
  toFun u :=
    { toFun := fun v =>
        { toFun := fun w => curvatureAt g p u v w
          map_add' := fun w w' => curvatureAt_add_third g p u v w w'
          map_smul' := fun r w => curvatureAt_smul_third g p r u v w }
      map_add' := by
        intro v v'
        ext w
        exact curvatureAt_add_second g p u v w v'
      map_smul' := by
        intro r v
        ext w
        exact curvatureAt_smul_second g p r u v w }
  map_add' := by
    intro u u'
    ext v w
    exact curvatureAt_add_first g p u v w u'
  map_smul' := by
    intro r u
    ext v w
    exact curvatureAt_smul_first g p r u v w

@[simp] theorem curvatureTrilinear_apply (p : M) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureTrilinear g p u v w = curvatureAt g p u v w := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Literal binding of the trilinear tangent map to the true canonical metric
connection curvature on arbitrary genuine global smooth tangent fields. -/
theorem riemannianCurvature_eq_curvatureTrilinear
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    FiniteModelRiemannianCurvature.riemannianCurvature g U V W p =
      curvatureTrilinear g p (U p) (V p) (W p) :=
  riemannianCurvature_eq_curvatureAt g U V W p

end NumStability.Geometry.Manifold.FiniteModelCurvatureTensor
