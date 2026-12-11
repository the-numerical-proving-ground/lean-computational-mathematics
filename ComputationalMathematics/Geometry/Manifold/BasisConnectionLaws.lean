import ComputationalMathematics.Geometry.Manifold.BasisChartCovariantDerivative
import ComputationalMathematics.Geometry.Manifold.BasisChartDifferentialTransport
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricCompatibility
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Genuine metric and torsion laws in an arbitrary actual finite model basis

The original model E/charted-space/tangent norm is retained throughout.
Actual differentiable tangent-section germs give actual finite-coordinate
derivatives. Actual metric Gram pairing and scalar chain give compatibility
of the actual basis local operator; genuine built-in bracket transport gives
its actual torsion. No connection, covariance or desired derivative profile is
supplied as an input. Empty finite bases are included. Overlap/global assembly
and independence of the chosen basis are subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.BasisConnectionLaws

open ChartGramTransition ChartTangentFieldTransport BasisChartCoordinates
open BasisChartCovariantDerivative BasisChartDifferentialTransport
open NumStability.Analysis.Geometry.CoordinateCovariantDerivative
open NumStability.Analysis.Geometry.CoordinateMetricCompatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- Actual finite-coordinate field value is the actual basis readout of
the original field at the original point. -/
theorem basisCoordinateField_at_chart (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) :
    basisCoordinateField e a W (e.equivFunL ((chartAt E a) p)) = basisReadout e a p (W p) := by
  let W₀ : M → E := fun q => W q
  change e.equivFunL (chartReadout (E := E) a
    ((chartAt E a).symm (e.equivFunL.symm (e.equivFunL ((chartAt E a) p))))
      (W₀ ((chartAt E a).symm (e.equivFunL.symm (e.equivFunL ((chartAt E a) p)))))) = _
  rw [e.equivFunL.symm_apply_apply, (chartAt E a).left_inv hp]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- Genuine differentiability of an actual section germ gives genuine
differentiability of its finite-basis coordinate field germ. -/
theorem basisCoordinateField_differentiableAt (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) p) :
    DifferentiableAt ℝ (basisCoordinateField e a W) (e.equivFunL ((chartAt E a) p)) := by
  let τ := trivializationAt E (TangentSpace (𝓘(ℝ, E))) a
  have hc := (τ.mdifferentiableAt_section_iff (𝓘(ℝ, E)) W hp).mp hW
  have hr : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E))
      (fun q => chartReadout (E := E) a q (W q)) p := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [(chartAt E a).open_source.mem_nhds hp] with q hq
    change (τ.linearMapAt ℝ q) (W q) = (τ ⟨q, W q⟩).2
    exact congrFun (τ.coe_linearMapAt_of_mem hq) (W q)
  have hr' : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E))
      (fun q => chartReadout (E := E) a q (W q)) ((chartAt E a).symm ((chartAt E a) p)) := by
    rw [(chartAt E a).left_inv hp]
    exact hr
  have hi : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a).symm ((chartAt E a) p) :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E a) ((chartAt E a).map_source hp)
  have ho : DifferentiableAt ℝ (coordinateField (E := E) a W) ((chartAt E a) p) :=
    mdifferentiableAt_iff_differentiableAt.mp (hr'.comp _ hi)
  have ho' : DifferentiableAt ℝ (coordinateField (E := E) a W)
      (e.equivFunL.symm (e.equivFunL ((chartAt E a) p))) := by
    rw [e.equivFunL.symm_apply_apply]
    exact ho
  exact e.equivFunL.toContinuousLinearMap.differentiableAt.comp _
    (ho'.comp _ e.equivFunL.symm.toContinuousLinearMap.differentiableAt)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
private theorem pairing_mdifferentiableAt (p : M)
    (W Z : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) p)
    (hZ : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (Z q)) p) :
    MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (W q) (Z q)) p := by
  have h := ((g.contMDiff p).mdifferentiableAt (by simp)).clm_bundle_apply₂ hW hZ
  simp only [mdifferentiableAt_totalSpace] at h
  exact h.2

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem basisCoordinateMetric_differentiableAt (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) :
    DifferentiableAt ℝ (basisCoordinateMetric g e a) (e.equivFunL ((chartAt E a) p)) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  exact (((basisCoordinateMetric_contDiffOn g e a) _ hz).contDiffAt
    ((basisChartTarget_isOpen e a).mem_nhds hz)).differentiableAt (by simp)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem basisCoordinateMetric_symm_germ (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) :
    ∀ᶠ z in 𝓝 (e.equivFunL ((chartAt E a) p)), (basisCoordinateMetric g e a z).IsSymm := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
  apply Matrix.IsSymm.ext
  intro i j
  simpa only [star_trivial] using (basisCoordinateMetric_posDef g e a z hz).isHermitian.apply i j

set_option backward.isDefEq.respectTransparency false in
/-- True metric compatibility of the actual local operator on the original
arbitrary finite model, from actual scalar-chain and coordinate metric laws. -/
theorem basisChartCovariantDerivative_metric_compatible (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (U W Z : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) p)
    (hZ : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (Z q)) p) :
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (W q) (Z q)) p : E →L[ℝ] ℝ) (U p) =
      g.inner p (basisChartCovariantDerivative g e a U W p) (Z p) +
        g.inner p (W p) (basisChartCovariantDerivative g e a U Z p) := by
  let F : M → ℝ := fun q => g.inner q (W q) (Z q)
  have hF := pairing_mdifferentiableAt g p W Z hW hZ
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have heq : basisCoordinateFunction e a F =ᶠ[𝓝 (e.equivFunL ((chartAt E a) p))]
      (fun z => basisCoordinateField e a W z ⬝ᵥ
        (basisCoordinateMetric g e a z *ᵥ basisCoordinateField e a Z z)) := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
    have hy : e.equivFunL.symm z ∈ (chartAt E a).target := hz
    have hc : e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z))) = z := by
      rw [(chartAt E a).right_inv hy, e.equivFunL.apply_symm_apply]
    have h := metric_pairing_basisCoordinates g e a ((chartAt E a).symm (e.equivFunL.symm z))
      ((chartAt E a).map_target hy) (W ((chartAt E a).symm (e.equivFunL.symm z)))
      (Z ((chartAt E a).symm (e.equivFunL.symm z)))
    rw [hc] at h
    simpa only [basisCoordinateFunction, basisInverseChart, Function.comp_apply, F,
      basisCoordinateField, basisReadout, coordinateField] using h
  have hc := basisCoordinateFunction_fderiv_apply e a p hp F hF (U p)
  rw [← basisCoordinateField_at_chart e a p hp U, heq.fderiv_eq] at hc
  rw [covariantDerivative_metric_compatible (basisCoordinateMetric g e a)
    (basisCoordinateField e a U) (basisCoordinateField e a W) (basisCoordinateField e a Z)
    (e.equivFunL ((chartAt E a) p)) (basisCoordinateMetric_posDef g e a _ hz)
    (basisCoordinateMetric_differentiableAt g e a p hp) (basisCoordinateMetric_symm_germ g e a p hp)
    (basisCoordinateField_differentiableAt e a p hp W hW)
    (basisCoordinateField_differentiableAt e a p hp Z hZ)] at hc
  rw [metric_pairing_basisCoordinates g e a p hp (basisChartCovariantDerivative g e a U W p) (Z p),
    metric_pairing_basisCoordinates g e a p hp (W p) (basisChartCovariantDerivative g e a U Z p),
    basisChartCovariantDerivative_readout g e a p hp U W,
    basisChartCovariantDerivative_readout g e a p hp U Z,
    ← basisCoordinateField_at_chart e a p hp W, ← basisCoordinateField_at_chart e a p hp Z]
  exact hc.symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite-basis local operator has torsion equal to the genuine
built-in manifold bracket, from actual scalar-free bracket transport. -/
theorem basisChartCovariantDerivative_torsion (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (U W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hU : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (U q)) p)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) p) :
    basisChartCovariantDerivative g e a U W p - basisChartCovariantDerivative g e a W U p =
      VectorField.mlieBracket (𝓘(ℝ, E)) U W p := by
  have hinj : Function.Injective (basisReadout e a p) := by
    intro x y h
    have hr : chartReadout (E := E) a p x = chartReadout (E := E) a p y :=
      e.equivFunL.injective h
    have h' := congrArg (inverseChartDerivative (E := E) a p) hr
    simpa only [inverseChartDerivative_chartReadout a p hp] using h'
  have hsub (x y : E) : basisReadout e a p (x - y) = basisReadout e a p x - basisReadout e a p y := by
    simp only [basisReadout, map_sub]
  apply hinj
  rw [hsub, basisChartCovariantDerivative_readout g e a p hp U W,
    basisChartCovariantDerivative_readout g e a p hp W U,
    covariantDerivative_torsion (basisCoordinateMetric g e a)
      (basisCoordinateField e a U) (basisCoordinateField e a W) (e.equivFunL ((chartAt E a) p))
      (basisCoordinateMetric_differentiableAt g e a p hp) (basisCoordinateMetric_symm_germ g e a p hp)]
  have h := basisCoordinateField_mlieBracket e a p hp U W hU hW
  rw [basisCoordinateField_at_chart e a p hp] at h
  exact h.symm

end NumStability.Geometry.Manifold.BasisConnectionLaws
