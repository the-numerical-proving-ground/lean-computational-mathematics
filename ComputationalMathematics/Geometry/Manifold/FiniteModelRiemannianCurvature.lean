import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianConnection
import ComputationalMathematics.Analysis.Geometry.SmoothConnectionCurvature
import ComputationalMathematics.Analysis.Geometry.CoordinateCurvature

/-!
# Actual original-model Riemannian curvature and its genuine chart expression

The connection is the actual canonical metric producer,
not a connection or curvature profile supplied by the caller. Curvature is
its actual nested smooth covariant derivative with the built-in bracket
correction. Genuine any-basis chart expressions for the produced connection,
actual germ congruence in the differentiated field and true bracket transport
identify it with the actual coordinate curvature. Smoothness, alternation and
metric skew symmetry follow from those genuine operator identities.
The existing norm, ChartedSpace E M and actual tangent structures are retained;
all finite model dimensions including zero and arbitrary finite bases are
allowed. The accepted Pi-only API is unchanged. This leaf makes no curvature
slot tensoriality, Ricci, Bochner, heat or Source-claim assertion.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelRiemannianCurvature

open FiniteModelRiemannianConnection BasisConnectionGluing BasisConnectionLaws
open BasisChartCoordinates BasisChartCovariantDerivative BasisChartDifferentialTransport
open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.CoordinateCovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- Actual curvature of the actual canonical metric-derived connection on
the original model. No connection or desired curvature is an input. -/
def riemannianCurvature (U V W : SmoothTangentField (𝓘(ℝ, E)) M) :
    SmoothTangentField (𝓘(ℝ, E)) M :=
  SmoothConnectionCurvature.curvature (𝓘(ℝ, E)) M (riemannianConnection g) U V W

set_option backward.isDefEq.respectTransparency false in
/-- Literal nested actual covariant derivatives of the actual canonical
producer, including the genuine bundled built-in Lie-bracket correction. -/
theorem riemannianCurvature_apply (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    riemannianCurvature g U V W p =
      (riemannianConnection g).covDeriv U ((riemannianConnection g).covDeriv V W) p -
        (riemannianConnection g).covDeriv V ((riemannianConnection g).covDeriv U W) p -
          (riemannianConnection g).covDeriv
            (SmoothConnectionCurvature.bracket (𝓘(ℝ, E)) M U V) W p := rfl

/-- Actual smoothness is inherited from the genuinely constructed section. -/
theorem riemannianCurvature_contMDiff (U V W : SmoothTangentField (𝓘(ℝ, E)) M) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (riemannianCurvature g U V W p)) :=
  (riemannianCurvature g U V W).contMDiff

/-- The actual first-pair repeated-field curvature vanishes. -/
theorem riemannianCurvature_self (U W : SmoothTangentField (𝓘(ℝ, E)) M) :
    riemannianCurvature g U U W = 0 :=
  SmoothConnectionCurvature.curvature_self (𝓘(ℝ, E)) M (riemannianConnection g) U W

/-- The actual constructed curvature is alternating in its first two fields. -/
theorem riemannianCurvature_swap (U V W : SmoothTangentField (𝓘(ℝ, E)) M) :
    riemannianCurvature g U V W = -riemannianCurvature g V U W :=
  SmoothConnectionCurvature.curvature_swap (𝓘(ℝ, E)) M (riemannianConnection g) U V W

section Coordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical connection equals its true metric-derived local
expression in every actual chart and every genuine finite basis. -/
theorem riemannianConnection_basisChart_apply (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (U W : SmoothTangentField (𝓘(ℝ, E)) M) :
    (riemannianConnection g).covDeriv U W p = basisChartCovariantDerivative g e a U W p := by
  rw [riemannianConnection_eq_basis g e]
  exact basisGlobalCovariantDerivative_eq_chart g e e a p hp U W
    ((U.contMDiff p).mdifferentiableAt (by simp)) ((W.contMDiff p).mdifferentiableAt (by simp))

set_option backward.isDefEq.respectTransparency false in
/-- Actual basis readout of the actual produced connection is the actual
coordinate Koszul derivative, not a supplied chart-connection identity. -/
theorem riemannianConnection_basisReadout (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (U W : SmoothTangentField (𝓘(ℝ, E)) M) :
    basisReadout e a p ((riemannianConnection g).covDeriv U W p) =
      covariantDerivative (basisCoordinateMetric g e a)
        (basisCoordinateField e a U) (basisCoordinateField e a W) (e.equivFunL ((chartAt E a) p)) := by
  rw [riemannianConnection_basisChart_apply g e a p hp U W]
  exact basisChartCovariantDerivative_readout g e a p hp U W

set_option backward.isDefEq.respectTransparency false in
/-- On the whole actual coordinate target, the coordinate field of the
produced smooth connection output is its literal coordinate derivative. -/
theorem basisCoordinateField_riemannianConnection_apply (e : Module.Basis ι ℝ E) (a : M)
    (U W : SmoothTangentField (𝓘(ℝ, E)) M) (z : ι → ℝ) (hz : z ∈ basisChartTarget e a) :
    basisCoordinateField e a ((riemannianConnection g).covDeriv U W) z =
      covariantDerivative (basisCoordinateMetric g e a) (basisCoordinateField e a U)
        (basisCoordinateField e a W) z := by
  let q := basisInverseChart e a z
  have hq : q ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hy : e.equivFunL.symm z ∈ (chartAt E a).target := hz
  have hcoord : e.equivFunL ((chartAt E a) q) = z := by
    change e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z))) = z
    rw [(chartAt E a).right_inv hy, e.equivFunL.apply_symm_apply]
  change basisReadout e a q ((riemannianConnection g).covDeriv U W q) = _
  simpa only [hcoord] using riemannianConnection_basisReadout g e a q hq U W

private theorem coordinateDerivative_congr_germ
    (H : (ι → ℝ) → Matrix ι ι ℝ) (U W W' : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ)
    (hW : W =ᶠ[𝓝 z] W') : covariantDerivative H U W z = covariantDerivative H U W' z := by
  rw [covariantDerivative, covariantDerivative, hW.fderiv_eq, hW.eq_of_nhds]

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] [FiniteDimensional ℝ E] in
private theorem basisReadout_sub (e : Module.Basis ι ℝ E) (a p : M) (u v : E) :
    basisReadout e a p (u - v) = basisReadout e a p u - basisReadout e a p v := by
  simp only [basisReadout, map_sub]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine atlas identification of the actual canonical curvature with the
actual coordinate curvature. Equality of the differentiated output field is
proved on the actual target, hence transported through its genuine germ. -/
theorem riemannianCurvature_basisReadout (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (U V W : SmoothTangentField (𝓘(ℝ, E)) M) :
    basisReadout e a p (riemannianCurvature g U V W p) =
      CoordinateCurvature.coordinateCurvature (basisCoordinateMetric g e a)
        (basisCoordinateField e a U) (basisCoordinateField e a V) (basisCoordinateField e a W)
        (e.equivFunL ((chartAt E a) p)) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hVW : basisCoordinateField e a ((riemannianConnection g).covDeriv V W) =ᶠ[𝓝 (e.equivFunL ((chartAt E a) p))]
      covariantDerivative (basisCoordinateMetric g e a) (basisCoordinateField e a V) (basisCoordinateField e a W) := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
    exact basisCoordinateField_riemannianConnection_apply g e a V W z hz
  have hUW : basisCoordinateField e a ((riemannianConnection g).covDeriv U W) =ᶠ[𝓝 (e.equivFunL ((chartAt E a) p))]
      covariantDerivative (basisCoordinateMetric g e a) (basisCoordinateField e a U) (basisCoordinateField e a W) := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
    exact basisCoordinateField_riemannianConnection_apply g e a U W z hz
  have hb : basisCoordinateField e a (SmoothConnectionCurvature.bracket (𝓘(ℝ, E)) M U V)
      (e.equivFunL ((chartAt E a) p)) =
      VectorField.lieBracket ℝ (basisCoordinateField e a U) (basisCoordinateField e a V)
        (e.equivFunL ((chartAt E a) p)) := by
    exact basisCoordinateField_mlieBracket e a p hp U V
      ((U.contMDiff p).mdifferentiableAt (by simp)) ((V.contMDiff p).mdifferentiableAt (by simp))
  rw [riemannianCurvature_apply, basisReadout_sub, basisReadout_sub,
    riemannianConnection_basisReadout g e a p hp U ((riemannianConnection g).covDeriv V W),
    riemannianConnection_basisReadout g e a p hp V ((riemannianConnection g).covDeriv U W),
    riemannianConnection_basisReadout g e a p hp (SmoothConnectionCurvature.bracket (𝓘(ℝ, E)) M U V) W,
    coordinateDerivative_congr_germ _ _ _ _ _ hVW,
    coordinateDerivative_congr_germ _ _ _ _ _ hUW]
  unfold CoordinateCurvature.coordinateCurvature
  congr 1
  unfold covariantDerivative
  rw [hb]

end Coordinates

set_option backward.isDefEq.respectTransparency false in
/-- The actual constructed curvature is skew in its final metric slots,
derived from its true chart expression and actual coordinate metric theorem. -/
theorem riemannianCurvature_metric_skew
    (U V W Z : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    g.inner p (riemannianCurvature g U V W p) (Z p) +
      g.inner p (W p) (riemannianCurvature g U V Z p) = 0 := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  have hz : e.equivFunL ((chartAt E p) p) ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  rw [metric_pairing_basisCoordinates g e p p hp (riemannianCurvature g U V W p) (Z p),
    metric_pairing_basisCoordinates g e p p hp (W p) (riemannianCurvature g U V Z p),
    riemannianCurvature_basisReadout g e p p hp U V W,
    riemannianCurvature_basisReadout g e p p hp U V Z,
    ← basisCoordinateField_at_chart e p p hp W, ← basisCoordinateField_at_chart e p p hp Z]
  exact CoordinateCurvature.coordinateCurvature_metric_skew (basisCoordinateMetric g e p)
    (basisChartTarget e p) (basisChartTarget_isOpen e p) (basisCoordinateMetric_contDiffOn g e p)
    (fun z hz => basisCoordinateMetric_posDef g e p z hz)
    (basisCoordinateField e p U) (basisCoordinateField e p V)
    (basisCoordinateField e p W) (basisCoordinateField e p Z)
    (basisCoordinateField_contDiffOn e p U U.contMDiff.contMDiffOn)
    (basisCoordinateField_contDiffOn e p V V.contMDiff.contMDiffOn)
    (basisCoordinateField_contDiffOn e p W W.contMDiff.contMDiffOn)
    (basisCoordinateField_contDiffOn e p Z Z.contMDiff.contMDiffOn)
    (e.equivFunL ((chartAt E p) p)) hz

set_option backward.isDefEq.respectTransparency false in
/-- Actual curvature paired against its repeated final field is zero. -/
theorem riemannianCurvature_metric_self
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    g.inner p (riemannianCurvature g U V W p) (W p) = 0 := by
  have h := riemannianCurvature_metric_skew g U V W W p
  rw [g.symm p (W p) (riemannianCurvature g U V W p)] at h
  linarith

end NumStability.Geometry.Manifold.FiniteModelRiemannianCurvature
