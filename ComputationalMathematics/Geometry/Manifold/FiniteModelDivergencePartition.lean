import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianDivergence
import ComputationalMathematics.Geometry.Manifold.FiniteChartSmoothPartition
import Mathlib.Topology.Algebra.Support

/-!
# Actual original-model divergence partition localization

The same actual finite subordinate smooth
partition localizes actual original-E tangent fields. Its genuine chart-target
indicator cutoff is transported only as finite coordinate values by the fixed
basis equivalence. Actual local coordinate regularity and true zero germs give
global smooth compact coordinate fields supported inside the basis chart
target. Actual divergence is local in support, and the SAME derivative sum-zero
partition identity cancels scalar product terms. No desired cutoff, support,
divergence or global IBP profile is supplied. Original E and matrix norms and
ChartedSpace E M are unchanged, with all finite zero endpoints retained.
Actual original-model global integral/Green transfer is a separate next leaf.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter Function
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelDivergencePartition

open FiniteModelRiemannianDivergence FiniteChartSmoothPartition RiemannianVolumeGluing
open BasisChartCoordinates BasisChartDifferentialTransport ChartTangentFieldTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- A genuine actual section zero germ forces actual divergence zero, via
the actual canonical basis/chart coordinate derivative germ. -/
theorem globalDivergence_eq_zero_of_eventuallyEq_zero
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (p : M)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (V q)) p)
    (hzero : (fun q => (V q : E)) =ᶠ[𝓝 p] 0) : globalDivergence g V p = 0 := by
  let e := Module.finBasis ℝ E
  let z := e.equivFunL ((chartAt E p) p)
  have hp := mem_chart_source E p
  have hz : e.equivFunL.symm z ∈ (chartAt E p).target := by
    simpa only [z, e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  have hinv : Tendsto (basisInverseChart e p) (𝓝 z) (𝓝 p) := by
    have hi := (chartAt E p).symm.continuousOn.continuousAt
      ((chartAt E p).open_target.mem_nhds hz)
    have h := hi.comp e.equivFunL.symm.continuous.continuousAt
    simpa only [ContinuousAt, basisInverseChart, Function.comp_apply, z,
      e.equivFunL.symm_apply_apply, (chartAt E p).left_inv hp] using h
  have hcoordinate : basisCoordinateField e p V =ᶠ[𝓝 z] 0 := by
    filter_upwards [hzero.comp_tendsto hinv] with w hw
    change V (basisInverseChart e p w) = (0 : E) at hw
    change e.equivFunL (chartReadout (E := E) p (basisInverseChart e p w)
      (V (basisInverseChart e p w))) = 0
    simp only [hw, map_zero]
  have hd : fderiv ℝ (basisCoordinateField e p V) z = 0 := by
    rw [hcoordinate.fderiv_eq]
    exact fderiv_const_apply (0 : Fin (Module.finrank ℝ E) → ℝ)
  have hv : basisCoordinateField e p V z = 0 := hcoordinate.self_of_nhds
  rw [globalDivergence_eq_basisChart g e p p hp V hV]
  change NumStability.Analysis.Geometry.CoordinateCovariantDivergence.covariantDivergence
    (basisCoordinateMetric g e p) (basisCoordinateField e p V) z = 0
  simp [NumStability.Analysis.Geometry.CoordinateCovariantDivergence.covariantDivergence,
    NumStability.Analysis.Geometry.CoordinateCovariantDivergence.covariantEndomorphism,
    hd, hv]

set_option backward.isDefEq.respectTransparency false in
/-- The actual divergence of an actual smooth section is supported in its
actual original-model support. No support law is assumed. -/
theorem globalDivergence_tsupport_subset
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (V p))) :
    tsupport (globalDivergence g V) ⊆ tsupport (fun p => (V p : E)) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra hnot
  exact hp (globalDivergence_eq_zero_of_eventuallyEq_zero g V p
    ((hV p).mdifferentiableAt (by simp)) (notMem_tsupport_iff_eventuallyEq.mp hnot))

section Partition
variable [T2Space M] [CompactSpace M]

/-- Actual original-E tangent field multiplied by the SAME constructed
finite chart-subordinate scalar partition. -/
def localizedField (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p :=
  fun p => finiteChartPartition C i p • V p

variable {ι : Type*} [Fintype ι]

/-- Actual global finite-coordinate field, using the true target indicator
cutoff in original E and a fixed basis change of coordinate values only. -/
def basisLocalizedCoordinateField (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) : (ι → ℝ) → (ι → ℝ) :=
  fun z => coordinateCutoff C i (e.equivFunL.symm z) • basisCoordinateField e (C.center i) V z

set_option backward.isDefEq.respectTransparency false in
/-- Only on the true basis target does actual localized-coordinate readout
equal the transported actual localized original-model section. -/
theorem basisLocalizedCoordinateField_eq_coordinateField (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (z : ι → ℝ)
    (hz : z ∈ basisChartTarget e (C.center i)) :
    basisLocalizedCoordinateField e C i V z =
      basisCoordinateField e (C.center i) (localizedField C i V) z := by
  simp only [basisLocalizedCoordinateField, coordinateCutoff_apply_of_mem C i _ hz,
    basisCoordinateField, coordinateField, localizedField, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine actual inverse-basis transport preserves the proved compact
cutoff; true coordinate regularity and zero germs give a globally smooth
compact vector field with support in the actual basis target. -/
theorem basisLocalizedCoordinateField_contDiff_compact (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (V p))) :
    ContDiff ℝ ∞ (basisLocalizedCoordinateField e C i V) ∧
      HasCompactSupport (basisLocalizedCoordinateField e C i V) ∧
        tsupport (basisLocalizedCoordinateField e C i V) ⊆ basisChartTarget e (C.center i) := by
  obtain ⟨hc, hcompact⟩ := coordinateCutoff_contDiff_compact (E := E) C i
  let c : (ι → ℝ) → ℝ := (coordinateCutoff C i) ∘ e.equivFunL.symm
  have hc' : ContDiff ℝ ∞ c := hc.comp e.equivFunL.symm.contDiff
  have hcompact' : HasCompactSupport c := hcompact.comp_homeomorph e.equivFunL.symm.toHomeomorph
  have hsubc : tsupport c ⊆ basisChartTarget e (C.center i) := by
    change tsupport ((coordinateCutoff C i) ∘ e.equivFunL.symm.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    exact fun z hz => coordinateCutoff_tsupport_subset C i hz
  have hW := basisCoordinateField_contDiffOn e (C.center i) V hV.contMDiffOn
  have hsub : tsupport (basisLocalizedCoordinateField e C i V) ⊆ tsupport c :=
    tsupport_smul_subset_left c (basisCoordinateField e (C.center i) V)
  refine ⟨?_, hcompact'.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hsubc⟩
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ basisChartTarget e (C.center i)
  · exact hc'.contDiffAt.smul (hW.contDiffAt ((basisChartTarget_isOpen e (C.center i)).mem_nhds hz))
  · have hnot : z ∉ tsupport c := fun hzc => hz (hsubc hzc)
    have hzero : c =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hprod : basisLocalizedCoordinateField e C i V =ᶠ[𝓝 z] (fun _ => (0 : ι → ℝ)) := by
      filter_upwards [hzero] with w hw
      change c w • basisCoordinateField e (C.center i) V w = 0
      simp only [hw, Pi.zero_apply, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ι → ℝ => (0 : ι → ℝ)) z).congr_of_eventuallyEq hprod

set_option backward.isDefEq.respectTransparency false in
/-- SAME actual partition derivative cancellation decomposes actual
original-model trace divergence, without a supplied partition/profile law. -/
theorem sum_globalDivergence_localizedField
    (C : FiniteChartCover (E := E) (M := M))
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (p : M)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (V q)) p) :
    (∑ i : Fin C.count, globalDivergence g (localizedField C i V) p) = globalDivergence g V p := by
  have heach (i : Fin C.count) : globalDivergence g (localizedField C i V) p =
      finiteChartPartition C i p * globalDivergence g V p +
        id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (finiteChartPartition C i) p : E →L[ℝ] ℝ) (V p)) :=
    globalDivergence_smul g (finiteChartPartition C i) V p
      (((finiteChartPartition C i).contMDiff p).mdifferentiableAt (by simp)) hV
  have hderiv : (∑ i : Fin C.count,
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (finiteChartPartition C i) p : E →L[ℝ] ℝ) (V p))) = 0 := by
    let D : Fin C.count → (E →L[ℝ] ℝ) := fun i => id (α := E →L[ℝ] ℝ)
      (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (finiteChartPartition C i) p)
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (id (α := E) (V p))
    have hD : (∑ i : Fin C.count, D i) = 0 := finiteChartPartition_mfderiv_sum_eq_zero C p
    have h := congrArg ev hD
    rw [map_sum, map_zero] at h
    exact h
  simp only [heach, Finset.sum_add_distrib, ← Finset.sum_mul,
    finiteChartPartition_sum_eq_one C p, hderiv, one_mul, add_zero]

end Partition


end NumStability.Geometry.Manifold.FiniteModelDivergencePartition
