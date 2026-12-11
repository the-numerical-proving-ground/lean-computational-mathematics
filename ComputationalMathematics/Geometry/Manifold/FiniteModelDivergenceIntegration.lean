import ComputationalMathematics.Geometry.Manifold.FiniteModelDivergencePartition
import ComputationalMathematics.Geometry.Manifold.FiniteBasisChartMeasure
import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeMass
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Actual global original-model divergence integration and Green

The same actual finite subordinate
partition gives genuine compact smooth finite-coordinate vector fields. Their
actual coordinate connection divergence has zero integral by proved local
metric IBP. Actual basis-normalized Haar/density transport and true chart-volume
restriction transfer this to the actual ORIGINAL E manifold, for ANY genuine
finite model basis. Actual differentiated-partition cancellation then gives
the global divergence integral zero. Actual connection Leibniz gives Green
with BOTH scalar integrabilities derived. No global IBP, support, transport,
integrability, heat or concentration profile is an input. Original E norm,
ChartedSpace E M and actual volume measure are retained, including all finite
zero-dimensional endpoints. Accepted Pi modules are unchanged; no Source,
global Laplacian realization or heat-flow assertion is made here.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelDivergenceIntegration

open FiniteModelRiemannianDivergence FiniteModelDivergencePartition FiniteBasisChartMeasure
open FiniteChartSmoothPartition RiemannianVolumeGluing RiemannianVolumeMass
open BasisChartCoordinates BasisChartDifferentialTransport
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Genuine local metric IBP on actual compact finite-coordinate fields,
with actual same-basis Haar transport, proves each localized original-model
trace-divergence integrable with zero actual manifold-volume integral. -/
theorem localizedField_divergence_integrable_integral_zero
    (e : Module.Basis ι ℝ E) (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (V p))) :
    Integrable (globalDivergence g (localizedField C i V)) (chartVolume g e C) ∧
      (∫ p, globalDivergence g (localizedField C i V) p ∂chartVolume g e C) = 0 := by
  let a := C.center i
  let Y := basisLocalizedCoordinateField e C i V
  let W := localizedField C i V
  let G := basisCoordinateMetric g e a
  let T := basisChartTarget e a
  let μ := metricCoordinateMeasure G T
  have hW : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (W p)) := (finiteChartPartition C i).contMDiff.smul_section hV
  have hD := (globalDivergence_contMDiff g W hW).continuous
  let : IsLocallyFiniteMeasure (chartVolume g e C) := chartVolume_locallyFinite g e C
  have hI : Integrable (globalDivergence g W) (chartVolume g e C) :=
    hD.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  refine ⟨hI, ?_⟩
  have hsubW : tsupport (fun p => (W p : E)) ⊆ (chartAt E a).source :=
    (tsupport_smul_subset_left (finiteChartPartition C i) (fun p => (V p : E))).trans
      (finiteChartPartition_subordinate C i)
  have hsubD : tsupport (globalDivergence g W) ⊆ (chartAt E a).source :=
    (globalDivergence_tsupport_subset g W hW).trans hsubW
  obtain ⟨hY, hYcomp, hYsub⟩ := basisLocalizedCoordinateField_contDiff_compact e C i V hV
  obtain ⟨_, hlocalzero⟩ := metric_local_integral_covariantDivergence_eq_zero G T
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) Y (hY.of_le (by simp)) hYcomp hYsub
  have haeT : ∀ᵐ z ∂μ, z ∈ T :=
    (withDensity_absolutelyContinuous ((Pi.basisFun ℝ ι).addHaar.restrict T)
      (fun z => ENNReal.ofReal (metricDensity G z))).ae_le
        (ae_restrict_mem (basisChartTarget_isOpen e a).measurableSet)
  have heq : (fun z => globalDivergence g W (basisInverseChart e a z)) =ᵐ[μ]
      covariantDivergence G Y := by
    filter_upwards [haeT] with z hz
    have hp : basisInverseChart e a z ∈ (chartAt E a).source := (chartAt E a).map_target hz
    have hpoint : e.equivFunL ((chartAt E a) (basisInverseChart e a z)) = z := by
      change e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z))) = z
      rw [(chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]
    have hcoordinate : Y =ᶠ[𝓝 z] basisCoordinateField e a W := by
      filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with w hw
      exact basisLocalizedCoordinateField_eq_coordinateField e C i V w hw
    have hvalue : Y z = basisCoordinateField e a W z := hcoordinate.self_of_nhds
    have hderiv : fderiv ℝ Y z = fderiv ℝ (basisCoordinateField e a W) z := hcoordinate.fderiv_eq
    rw [globalDivergence_eq_basisChart g e a _ hp W ((hW _).mdifferentiableAt (by simp)), hpoint]
    unfold covariantDivergence covariantEndomorphism
    rw [hderiv, hvalue]
  calc
    (∫ p, globalDivergence g W p ∂chartVolume g e C) =
        ∫ z, globalDivergence g W (basisInverseChart e a z) ∂μ :=
      integral_chartVolume_of_tsupport_subset_basis g e C a _ hD hsubD
    _ = ∫ z, covariantDivergence G Y z ∂μ := integral_congr_ae heq
    _ = 0 := hlocalzero

set_option backward.isDefEq.respectTransparency false in
/-- True SAME finite-partition cancellation gives actual original-model
divergence integrability and zero integral for the actual chart-glued volume. -/
theorem globalDivergence_integrable_integral_zero
    (e : Module.Basis ι ℝ E) (C : FiniteChartCover (E := E) (M := M))
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (V p))) :
    Integrable (globalDivergence g V) (chartVolume g e C) ∧
      (∫ p, globalDivergence g V p ∂chartVolume g e C) = 0 := by
  have heach (i : Fin C.count) := localizedField_divergence_integrable_integral_zero g e C i V hV
  let : IsLocallyFiniteMeasure (chartVolume g e C) := chartVolume_locallyFinite g e C
  refine ⟨(globalDivergence_contMDiff g V hV).continuous.integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact, ?_⟩
  calc
    (∫ p, globalDivergence g V p ∂chartVolume g e C) =
        ∫ p, ∑ i : Fin C.count, globalDivergence g (localizedField C i V) p ∂chartVolume g e C := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun p =>
        (sum_globalDivergence_localizedField g C V p ((hV p).mdifferentiableAt (by simp))).symm)
    _ = ∑ i : Fin C.count, ∫ p, globalDivergence g (localizedField C i V) p ∂chartVolume g e C :=
      integral_finsetSum Finset.univ (fun i _ => (heach i).1)
    _ = 0 := by
      have hz (i : Fin C.count) := (heach i).2
      simp only [hz, Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Actual global original-model Green from the actual trace product law,
with BOTH integrability conclusions derived for the actual metric volume. -/
theorem global_integration_by_parts
    (e : Module.Basis ι ℝ E) (C : FiniteChartCover (E := E) (M := M))
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (V p))) :
    Integrable (fun p => f p * globalDivergence g V p) (chartVolume g e C) ∧
      Integrable (fun p => id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (V p)))
        (chartVolume g e C) ∧
      (∫ p, f p * globalDivergence g V p ∂chartVolume g e C) =
        -(∫ p, id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (V p))
          ∂chartVolume g e C) := by
  let A : M → ℝ := fun p => f p * globalDivergence g V p
  let B : M → ℝ := fun p => id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (V p))
  let W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p := fun p => f p • V p
  have hW : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (W p)) := hf.smul_section hV
  obtain ⟨hDW, hzero⟩ := globalDivergence_integrable_integral_zero g e C W hW
  let : IsLocallyFiniteMeasure (chartVolume g e C) := chartVolume_locallyFinite g e C
  have hA : Integrable A (chartVolume g e C) :=
    (hf.continuous.mul (globalDivergence_contMDiff g V hV).continuous).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hpoint (p : M) : globalDivergence g W p = A p + B p :=
    globalDivergence_smul g f V p ((hf p).mdifferentiableAt (by simp))
      ((hV p).mdifferentiableAt (by simp))
  have hB : Integrable B (chartVolume g e C) := by
    apply (hDW.sub hA).congr
    exact Eventually.of_forall (fun p => by
      change globalDivergence g W p - A p = B p
      rw [hpoint]
      exact add_sub_cancel_left _ _)
  refine ⟨hA, hB, ?_⟩
  have hsum := integral_add hA hB
  have hfun : (fun p => A p + B p) = globalDivergence g W := funext (fun p => (hpoint p).symm)
  rw [hfun, hzero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum.symm


end NumStability.Geometry.Manifold.FiniteModelDivergenceIntegration
