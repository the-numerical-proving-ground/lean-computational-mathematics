import ComputationalMathematics.Geometry.Manifold.ChartTangentFieldTransport
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Actual finite-basis coordinates in the original manifold model

A supplied genuine finite basis gives its actual continuous
linear coordinate equivalence. Existing manifold charts remain unchanged:
only their coordinate values are composed with that fixed equivalence.
The actual supplied metric gives the actual Gram family; actual tangent
readouts, fields and inverse-chart lifts give their finite-basis coordinates.
Their smoothness, positivity, recovery and metric pairing are conclusions.
No alternative model norm, global charted-space instance, tangent norm,
global frame or connection profile is installed. Empty finite bases are allowed.
The general-model connection itself and its scalar/bracket transport are
subsequent obligations; this foundation alone asserts no such connection.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.BasisChartCoordinates

open ChartGramTransition MetricChartDensity ChartTangentFieldTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Actual chart target expressed in a fixed genuine finite model basis. -/
def basisChartTarget (e : Module.Basis ι ℝ E) (a : M) : Set (ι → ℝ) :=
  e.equivFunL.symm ⁻¹' (chartAt E a).target

/-- Actual tangent readout expressed in the fixed finite basis. -/
def basisReadout (e : Module.Basis ι ℝ E) (a p : M) (v : E) : ι → ℝ :=
  e.equivFunL (chartReadout (E := E) a p v)

/-- Actual tangent field in the finite-basis coordinate values of an existing
chart; the original manifold model and charted-space structure are retained. -/
def basisCoordinateField (e : Module.Basis ι ℝ E) (a : M)
    (W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (z : ι → ℝ) : ι → ℝ :=
  e.equivFunL (coordinateField (E := E) a W (e.equivFunL.symm z))

/-- A finite-coordinate field lifted into the original actual tangent bundle,
using the actual inverse chart and fixed basis equivalence. -/
def basisChartLift (e : Module.Basis ι ℝ E) (a : M) (Y : (ι → ℝ) → (ι → ℝ)) :
    ∀ p : M, TangentSpace (𝓘(ℝ, E)) p :=
  chartLift (E := E) a (fun y => e.equivFunL.symm (Y (e.equivFunL y)))

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- Actual metric Gram matrix at the actual inverse-chart point corresponding
to finite-basis coordinate values. No coordinate metric profile is supplied. -/
def basisCoordinateMetric (e : Module.Basis ι ℝ E) (a : M) (z : ι → ℝ) : Matrix ι ι ℝ :=
  metricChartGram g e a ((chartAt E a).symm (e.equivFunL.symm z))

omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- The actual finite-basis chart target is open with its existing Pi norm. -/
theorem basisChartTarget_isOpen (e : Module.Basis ι ℝ E) (a : M) :
    IsOpen (basisChartTarget e a) :=
  (chartAt E a).open_target.preimage e.equivFunL.symm.continuous

set_option backward.isDefEq.respectTransparency false in
/-- The genuine supplied metric yields a genuinely smooth finite-coordinate
Gram family, by actual inverse chart and fixed continuous linear equivalence. -/
theorem basisCoordinateMetric_contDiffOn (e : Module.Basis ι ℝ E) (a : M) :
    ContDiffOn ℝ ∞ (basisCoordinateMetric g e a) (basisChartTarget e a) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have hm := metricChartGram_entry_contMDiffOn g e a i j
  have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (chartAt E a).symm (chartAt E a).target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
  have he : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  exact (hm.comp (hi.comp he (fun z hz => hz))
    (fun z hz => (chartAt E a).map_target hz)).contDiffOn

/-- Actual positive definiteness is inherited from the actual metric and
actual inverse-chart finite basis, including the empty basis. -/
theorem basisCoordinateMetric_posDef (e : Module.Basis ι ℝ E) (a : M) (z : ι → ℝ)
    (hz : z ∈ basisChartTarget e a) : (basisCoordinateMetric g e a z).PosDef :=
  metricChartGram_posDef g e a ((chartAt E a).symm (e.equivFunL.symm z))
    ((chartAt E a).map_target hz)

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth tangent sections give smooth finite-basis coordinate
fields, by fixed continuous-linear changes on the checked actual readout. -/
theorem basisCoordinateField_contDiffOn (e : Module.Basis ι ℝ E) (a : M)
    (W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hW : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (W p)) (chartAt E a).source) :
    ContDiffOn ℝ ∞ (basisCoordinateField e a W) (basisChartTarget e a) := by
  have hc := coordinateField_contDiffOn (E := E) a W hW
  exact e.equivFunL.contDiff.comp_contDiffOn
    (hc.comp e.equivFunL.symm.contDiff.contDiffOn (fun z hz => hz))

set_option backward.isDefEq.respectTransparency false in
/-- Genuinely smooth finite-coordinate fields lift to actual locally smooth
sections of the original tangent bundle, without changing its model norm. -/
theorem basisChartLift_contMDiffOn (e : Module.Basis ι ℝ E) (a : M)
    (Y : (ι → ℝ) → (ι → ℝ)) (hY : ContDiffOn ℝ ∞ Y (basisChartTarget e a)) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (basisChartLift e a Y p)) (chartAt E a).source := by
  apply chartLift_contMDiffOn (E := E)
  apply e.equivFunL.symm.contDiff.comp_contDiffOn
  apply hY.comp e.equivFunL.contDiff.contDiffOn
  intro y hy
  change e.equivFunL.symm (e.equivFunL y) ∈ (chartAt E a).target
  simpa only [e.equivFunL.symm_apply_apply] using hy

set_option backward.isDefEq.respectTransparency false in
/-- Actual finite-basis readout recovers every lifted coordinate value. -/
theorem basisReadout_basisChartLift (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (Y : (ι → ℝ) → (ι → ℝ)) :
    basisReadout e a p (basisChartLift e a Y p) = Y (e.equivFunL ((chartAt E a) p)) := by
  change e.equivFunL (chartReadout (E := E) a p
    (chartLift (E := E) a (fun y => e.equivFunL.symm (Y (e.equivFunL y))) p)) = _
  rw [chartReadout_chartLift (E := E) a p hp, e.equivFunL.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Lifting the actual finite-basis coordinate field recovers the actual
original tangent section on the actual chart source. -/
theorem basisChartLift_basisCoordinateField (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) :
    basisChartLift e a (basisCoordinateField e a W) p = W p := by
  have he : (fun y : E => e.equivFunL.symm (basisCoordinateField e a W (e.equivFunL y))) =
      coordinateField (E := E) a W := by
    funext y
    simp only [basisCoordinateField, e.equivFunL.symm_apply_apply]
  change chartLift (E := E) a
    (fun y => e.equivFunL.symm (basisCoordinateField e a W (e.equivFunL y))) p = W p
  rw [he]
  exact chartLift_coordinateField (E := E) a p hp W

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric pairing equals its actual finite-basis coordinate
Gram pairing. This binds future finite-model connection formulas to the
original supplied metric rather than an auxiliary norm or pairing profile. -/
theorem metric_pairing_basisCoordinates (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (u v : E) :
    g.inner p u v = basisReadout e a p u ⬝ᵥ
      (basisCoordinateMetric g e a (e.equivFunL ((chartAt E a) p)) *ᵥ basisReadout e a p v) := by
  have h := metric_pairing_eq_chartGram g e a p hp u v
  simpa only [basisReadout, basisCoordinateMetric, e.equivFunL.symm_apply_apply,
    (chartAt E a).left_inv hp, Module.Basis.equivFunL_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h

end NumStability.Geometry.Manifold.BasisChartCoordinates
