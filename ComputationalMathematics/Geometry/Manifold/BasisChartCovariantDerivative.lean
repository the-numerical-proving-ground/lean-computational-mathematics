import ComputationalMathematics.Geometry.Manifold.BasisChartCoordinates
import ComputationalMathematics.Analysis.Geometry.CoordinateCoefficientRegularity

/-!
# Actual metric-derived local connection in an arbitrary finite model basis

The original manifold model E, actual charted-space and actual tangent
structures remain unchanged. A supplied genuine finite basis provides only
coordinate values. The actual metric Gram family and actual coordinate fields
are inputs to the checked finite-coordinate Koszul operator; its actual output
is lifted through the actual original inverse chart and fixed basis equivalence.
Readout and local smooth-output conclusions follow from the actual proved
coordinate and regularity bridges. No connection/coefficient/profile or norm
replacement is supplied. Empty finite bases are included. Actual metric and
built-in torsion laws, overlap and global assembly remain separate here.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.BasisChartCovariantDerivative

open BasisChartCoordinates
open NumStability.Analysis.Geometry.CoordinateCovariantDerivative
open NumStability.Analysis.Geometry.CoordinateCoefficientRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The actual metric-derived local operator on the original tangent bundle,
using the actual finite-basis Gram family and actual coordinate fields. -/
def basisChartCovariantDerivative (e : Module.Basis ι ℝ E) (a : M)
    (U W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) :
    ∀ p : M, TangentSpace (𝓘(ℝ, E)) p :=
  basisChartLift e a (covariantDerivative (basisCoordinateMetric g e a)
    (basisCoordinateField e a U) (basisCoordinateField e a W))

set_option backward.isDefEq.respectTransparency false in
/-- The actual basis readout of the actual local output is exactly its
actual finite-coordinate Koszul derivative at the actual chart coordinate. -/
theorem basisChartCovariantDerivative_readout (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (U W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) :
    basisReadout (E := E) e a p (basisChartCovariantDerivative g e a U W p) =
      covariantDerivative (basisCoordinateMetric g e a)
        (basisCoordinateField e a U) (basisCoordinateField e a W)
        (e.equivFunL ((chartAt E a) p)) :=
  basisReadout_basisChartLift (E := E) e a p hp _

set_option backward.isDefEq.respectTransparency false in
/-- Genuine locally smooth actual output in the original arbitrary model,
from actual smooth metric and tangent sections, with no desired profile. -/
theorem basisChartCovariantDerivative_contMDiffOn (e : Module.Basis ι ℝ E) (a : M)
    (U W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hU : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (U p)) (chartAt E a).source)
    (hW : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (W p)) (chartAt E a).source) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (basisChartCovariantDerivative g e a U W p))
      (chartAt E a).source := by
  apply basisChartLift_contMDiffOn (E := E) e a
  exact covariantDerivative_contDiffOn (basisCoordinateMetric g e a)
    (basisChartTarget e a) (basisChartTarget_isOpen e a)
    (basisCoordinateMetric_contDiffOn g e a)
    (fun z hz => basisCoordinateMetric_posDef g e a z hz)
    (basisCoordinateField e a U) (basisCoordinateField e a W)
    (basisCoordinateField_contDiffOn e a U hU) (basisCoordinateField_contDiffOn e a W hW)

end NumStability.Geometry.Manifold.BasisChartCovariantDerivative
