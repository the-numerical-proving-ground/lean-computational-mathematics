import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciContraction
import ComputationalMathematics.Analysis.Geometry.CoordinateRicciSymmetry

/-!
# Actual original-model Ricci symmetry and first Bianchi identity

The proved actual atlas trace formula transfers genuine coordinate Ricci
symmetry. The actual basis tangent readout is injective, and its proved
curvature formula transfers the genuine first Bianchi identity. These are
conclusions about the actual canonical metric connection, not supplied
curvature symmetries. Original models, tangent structures and unaveraged trace
are unchanged in every finite dimension, including zero. No lower bound,
Bochner, heat or global analysis statement is claimed.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelCurvatureSymmetries

open BasisChartCoordinates FiniteModelCurvaturePointValues FiniteModelCurvatureTensor
open FiniteModelRicciContraction
open NumStability.Analysis.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual unaveraged Ricci is symmetric, by its proved actual atlas trace
formula and genuine coordinate metric-curvature symmetry. -/
theorem ricci_symmetric (p : M) (v w : TangentSpace (𝓘(ℝ, E)) p) :
    ricci g p v w = ricci g p w v := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  rw [ricci_eq_coordinateRicci g e p p hp v w,
    ricci_eq_coordinateRicci g e p p hp w v]
  exact CoordinateRicciSymmetry.coordinateRicci_symmetric (basisCoordinateMetric g e p)
    (basisChartTarget e p) (basisChartTarget_isOpen e p) (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz)
    (e.equivFunL ((chartAt E p) p)) hz (basisReadout e p p v) (basisReadout e p p w)

set_option backward.isDefEq.respectTransparency false in
/-- The actual bundled tangent Ricci bilinear form is symmetric. -/
theorem ricciBilinear_symmetric (p : M) (v w : TangentSpace (𝓘(ℝ, E)) p) :
    ricciBilinear g p v w = ricciBilinear g p w v :=
  ricci_symmetric g p v w

set_option backward.isDefEq.respectTransparency false in
/-- The actual tangent curvature satisfies the first Bianchi identity;
injective actual tangent coordinates transfer the proved coordinate identity. -/
theorem curvatureAt_bianchi (p : M) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureAt g p u v w + curvatureAt g p v w u + curvatureAt g p w u v = 0 := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  apply (basisTangentEquiv e p p hp).injective
  rw [map_add, map_add, map_zero]
  change basisReadout e p p (curvatureAt g p u v w) +
    basisReadout e p p (curvatureAt g p v w u) +
    basisReadout e p p (curvatureAt g p w u v) = 0
  rw [curvatureAt_basisReadout g e p p hp u v w,
    curvatureAt_basisReadout g e p p hp v w u,
    curvatureAt_basisReadout g e p p hp w u v]
  exact CoordinateCurvatureBianchi.coordinateCurvature_bianchi_const
    (basisCoordinateMetric g e p) (basisChartTarget e p) (basisChartTarget_isOpen e p)
    (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz)
    (basisReadout e p p u) (basisReadout e p p v) (basisReadout e p p w)
    (e.equivFunL ((chartAt E p) p)) hz

set_option backward.isDefEq.respectTransparency false in
/-- The actual nested linear curvature tensor has the actual cyclic identity. -/
theorem curvatureTrilinear_bianchi (p : M) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureTrilinear g p u v w + curvatureTrilinear g p v w u +
      curvatureTrilinear g p w u v = 0 :=
  curvatureAt_bianchi g p u v w

set_option backward.isDefEq.respectTransparency false in
/-- The canonical metric connection curvature on genuine global smooth fields
satisfies first Bianchi through its actual tangent-value binding. -/
theorem riemannianCurvature_bianchi (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    FiniteModelRiemannianCurvature.riemannianCurvature g U V W p +
      FiniteModelRiemannianCurvature.riemannianCurvature g V W U p +
      FiniteModelRiemannianCurvature.riemannianCurvature g W U V p = 0 := by
  rw [riemannianCurvature_eq_curvatureAt g U V W p,
    riemannianCurvature_eq_curvatureAt g V W U p,
    riemannianCurvature_eq_curvatureAt g W U V p]
  exact curvatureAt_bianchi g p (U p) (V p) (W p)

end NumStability.Geometry.Manifold.FiniteModelCurvatureSymmetries
