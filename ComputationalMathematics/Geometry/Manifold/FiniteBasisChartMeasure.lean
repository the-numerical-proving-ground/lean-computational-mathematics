import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeGluing
import ComputationalMathematics.Geometry.Manifold.BasisChartDifferentialTransport
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricIntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual finite-basis coordinate transport of the actual chart measure

The actual basis-normalized Haar measure is
transported by the actual fixed basis equivalence to the actual standard Pi
basis Haar measure. Restriction and literal density transport prove that the
existing original-model chart measure is the map of the actual coordinate
metric-density measure by the genuine basis inverse chart. No determinant
factor, normalization, pushforward identity or integration profile is supplied.
All finite dimensions including zero and the original model norm/ChartedSpace
are retained. This proves chart integral transport, not a global divergence
zero integral, Green identity, Laplacian, heat flow or Source statement.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal
namespace NumStability.Geometry.Manifold.FiniteBasisChartMeasure

open RiemannianVolumeGluing ChartDensityChangeOfVariables
open BasisChartCoordinates BasisChartDifferentialTransport
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts

private theorem map_withDensity_equiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (μ : Measure α) (w : β → ℝ≥0∞) :
    Measure.map e (μ.withDensity (fun x => w (e x))) = (Measure.map e μ).withDensity w := by
  ext s hs
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    e.restrict_map, lintegral_map_equiv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- The pinned actual basis Haar theorem transports the genuine basis
measure to the standard coordinate basis measure, with no Jacobian premise. -/
theorem basis_addHaar_map (e : Module.Basis ι ℝ E) :
    Measure.map e.equivFunL e.addHaar = (Pi.basisFun ℝ ι).addHaar := by
  classical
  rw [Module.Basis.map_addHaar e e.equivFunL]
  congr 1
  apply DFunLike.ext
  intro i
  funext j
  change e.equivFun (e i) j = (Pi.basisFun ℝ ι) i j
  simpa only [Pi.basisFun_apply, Pi.single_apply, eq_comm] using
    (Module.Basis.equivFun_self e i j)

set_option backward.isDefEq.respectTransparency false in
private theorem basis_addHaar_map_symm (e : Module.Basis ι ℝ E) :
    Measure.map e.equivFunL.symm (Pi.basisFun ℝ ι).addHaar = e.addHaar := by
  let em := e.equivFunL.toHomeomorph.toMeasurableEquiv
  have hm : Measure.map em e.addHaar = (Pi.basisFun ℝ ι).addHaar := basis_addHaar_map e
  have h := congrArg (Measure.map em.symm) hm
  simpa only [MeasurableEquiv.map_symm_map] using! h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Actual inverse-basis transport respects the literal restricted basis
Haar measure for every set, before introducing any metric density. -/
theorem basis_addHaar_restrict_map (e : Module.Basis ι ℝ E) (S : Set E) :
    Measure.map e.equivFunL.symm
      ((Pi.basisFun ℝ ι).addHaar.restrict (e.equivFunL.symm ⁻¹' S)) = e.addHaar.restrict S := by
  let em := e.equivFunL.toHomeomorph.toMeasurableEquiv
  have h := em.symm.restrict_map (Pi.basisFun ℝ ι).addHaar S
  change (Measure.map e.equivFunL.symm (Pi.basisFun ℝ ι).addHaar).restrict S =
    Measure.map e.equivFunL.symm
      ((Pi.basisFun ℝ ι).addHaar.restrict (e.equivFunL.symm ⁻¹' S)) at h
  rw [basis_addHaar_map_symm e] at h
  exact h.symm

variable [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [MeasurableSpace M] [BorelSpace M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSpace M] [BorelSpace M] in
/-- The genuine actual basis Gram density and actual basis-normalized Haar
measure give literal density transport. No extra determinant appears because
the same basis defines the Gram and Haar normalizations. -/
theorem coordinateMeasure_basis_map (e : Module.Basis ι ℝ E) (a : M) :
    Measure.map e.equivFunL.symm
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) =
      (e.addHaar.restrict (chartAt E a).target).withDensity
        (fun y => ENNReal.ofReal (coordinateDensity g e a y)) := by
  let em := e.equivFunL.toHomeomorph.toMeasurableEquiv
  have h := map_withDensity_equiv em.symm
    ((Pi.basisFun ℝ ι).addHaar.restrict (basisChartTarget e a))
      (fun y => ENNReal.ofReal (coordinateDensity g e a y))
  change Measure.map e.equivFunL.symm
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) =
    (Measure.map e.equivFunL.symm ((Pi.basisFun ℝ ι).addHaar.restrict
      (e.equivFunL.symm ⁻¹' (chartAt E a).target))).withDensity
        (fun y => ENNReal.ofReal (coordinateDensity g e a y)) at h
  rw [basis_addHaar_restrict_map] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem basisInverseChart_aemeasurable (e : Module.Basis ι ℝ E) (a : M) :
    AEMeasurable (basisInverseChart e a)
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) := by
  have hi : AEMeasurable e.equivFunL.symm
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) :=
    e.equivFunL.symm.continuous.measurable.aemeasurable
  have ho : AEMeasurable (chartAt E a).symm
      (Measure.map e.equivFunL.symm
        (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a))) := by
    rw [coordinateMeasure_basis_map]
    exact inverseChart_aemeasurable g e a
  exact ho.comp_aemeasurable hi

set_option backward.isDefEq.respectTransparency false in
/-- The existing actual original-E chart measure is literally the map by
the genuine basis inverse chart of the actual standard-coordinate metric
measure. Only supported a.e. inverse-chart measurability is used. -/
theorem localChartMeasure_eq_basisMap (e : Module.Basis ι ℝ E) (a : M) :
    localChartMeasure g e a = Measure.map (basisInverseChart e a)
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) := by
  have hi : AEMeasurable e.equivFunL.symm
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) :=
    e.equivFunL.symm.continuous.measurable.aemeasurable
  have ho : AEMeasurable (chartAt E a).symm
      (Measure.map e.equivFunL.symm
        (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a))) := by
    rw [coordinateMeasure_basis_map]
    exact inverseChart_aemeasurable g e a
  have h := AEMeasurable.map_map_of_aemeasurable ho hi
  rw [coordinateMeasure_basis_map] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Genuine Bochner integral transport in the actual finite-basis chart
coordinates; actual continuity supplies measurability, not a desired law. -/
theorem integral_localChartMeasure_basis (e : Module.Basis ι ℝ E) (a : M)
    (f : M → ℝ) (hf : Continuous f) :
    (∫ p, f p ∂localChartMeasure g e a) =
      ∫ z, f (basisInverseChart e a z)
        ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) := by
  rw [localChartMeasure_eq_basisMap]
  exact integral_map (basisInverseChart_aemeasurable g e a) hf.aestronglyMeasurable

variable [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- Actual chart-volume restriction and genuine measure transport compute
the actual integral of any continuous chart-supported scalar, in ANY finite
model basis with its matching Haar normalization. -/
theorem integral_chartVolume_of_tsupport_subset_basis
    (e : Module.Basis ι ℝ E) (C : FiniteChartCover (E := E) (M := M)) (a : M)
    (f : M → ℝ) (hf : Continuous f) (hsub : tsupport f ⊆ (chartAt E a).source) :
    (∫ p, f p ∂chartVolume g e C) =
      ∫ z, f (basisInverseChart e a z)
        ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) := by
  have hz : ∀ p, p ∉ (chartAt E a).source → f p = 0 := by
    intro p hp
    by_contra hfp
    exact hp (hsub (subset_tsupport f hfp))
  calc
    (∫ p, f p ∂chartVolume g e C) = ∫ p in (chartAt E a).source, f p ∂chartVolume g e C :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ p in (chartAt E a).source, f p ∂localChartMeasure g e a := by
      rw [chartVolume_restrict_chart]
    _ = ∫ p, f p ∂localChartMeasure g e a :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hz
    _ = _ := integral_localChartMeasure_basis g e a f hf


end NumStability.Geometry.Manifold.FiniteBasisChartMeasure
