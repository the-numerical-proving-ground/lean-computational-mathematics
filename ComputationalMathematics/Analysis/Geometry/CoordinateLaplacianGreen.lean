import ComputationalMathematics.Analysis.Geometry.CoordinateMetricIntegrationByParts
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricGradient
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Actual gradient support and local Laplacian Green identity

The gradient is the existing actual
inverse-metric raising of the actual differential. Its support is contained
in the support of the scalar function, without a regularity premise on the
metric outside the chart. Smoothness on the open metric domain and its actual
zero germ off the scalar support prove global smoothness and compact support.
The Laplacian is the existing actual covariant-divergence trace applied to
this actual gradient. Local metric IBP and actual metric duality yield Green's
identity with both integrability conclusions. No gradient, Laplacian, support,
extension, divergence or IBP profile is supplied. Every finite coordinate
dimension including zero and the original norms are retained.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Measure Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Analysis.Geometry.CoordinateLaplacianGreen

open CoordinateKoszul CoordinateMetricGradient CoordinateCovariantDivergence
  CoordinateMetricIntegrationByParts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Off the actual scalar support, its actual derivative and actual raised
gradient vanish, without any differentiability or positivity assumption on G. -/
theorem metricGradient_eq_zero_of_notMem_tsupport
    (G : CoordinateVector ι → Matrix ι ι ℝ) (h : CoordinateVector ι → ℝ)
    (p : CoordinateVector ι) (hp : p ∉ tsupport h) : metricGradient G h p = 0 := by
  have hD : fderiv ℝ h p = 0 := fderiv_of_notMem_tsupport ℝ hp
  have hcoordinates : differentialCoordinates h p = 0 := by
    ext i
    simp only [differentialCoordinates, hD, zero_apply, Pi.zero_apply]
  rw [metricGradient, hcoordinates, Matrix.mulVec_zero]

/-- The support of the genuine metric gradient is contained in the actual
scalar support; this is not a supplied support law. -/
theorem metricGradient_tsupport_subset
    (G : CoordinateVector ι → Matrix ι ι ℝ) (h : CoordinateVector ι → ℝ) :
    tsupport (metricGradient G h) ⊆ tsupport h := by
  change closure (Function.support (metricGradient G h)) ⊆ tsupport h
  apply closure_minimal _ (isClosed_tsupport h)
  intro p hp
  by_contra hnot
  exact hp (metricGradient_eq_zero_of_notMem_tsupport G h p hnot)

set_option backward.isDefEq.respectTransparency false in
/-- Actual local metric smoothness and a compactly supported smooth scalar
produce a globally smooth compact gradient without a global metric extension. -/
theorem metricGradient_contDiff_compact_of_tsupport_subset
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (h : CoordinateVector ι → ℝ) (hh : ContDiff ℝ ∞ h)
    (hcomp : HasCompactSupport h) (hsub : tsupport h ⊆ S) :
    ContDiff ℝ ∞ (metricGradient G h) ∧ HasCompactSupport (metricGradient G h) ∧
      tsupport (metricGradient G h) ⊆ S := by
  have hsupp := metricGradient_tsupport_subset G h
  have hlocal := metricGradient_contDiffOn G h S hS hG hh.contDiffOn hpos
  have hglobal : ContDiff ℝ ∞ (metricGradient G h) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport h
    · exact hlocal.contDiffAt (hS.mem_nhds (hsub hp))
    · have hnot : p ∉ tsupport (metricGradient G h) := fun hpg => hp (hsupp hpg)
      have hzero : metricGradient G h =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : CoordinateVector ι =>
        (0 : CoordinateVector ι)) p).congr_of_eventuallyEq hzero
  exact ⟨hglobal, hcomp.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hsub⟩

/-- The actual constructed coordinate connection defines the actual Laplacian. -/
def metricLaplacian (G : CoordinateVector ι → Matrix ι ι ℝ)
    (h : CoordinateVector ι → ℝ) (p : CoordinateVector ι) : ℝ :=
  covariantDivergence G (metricGradient G h) p

private theorem ae_mem_metricDomain
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι)) (hS : IsOpen S) :
    ∀ᵐ p ∂metricCoordinateMeasure G S, p ∈ S :=
  (withDensity_absolutelyContinuous ((Pi.basisFun ℝ ι).addHaar.restrict S)
    (fun p => ENNReal.ofReal (metricDensity G p))).ae_le (ae_restrict_mem hS.measurableSet)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine local Laplacian is integrable and has zero total integral
against the actual metric coordinate measure, with all support facts derived. -/
theorem metricLaplacian_integrable_integral_zero
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (h : CoordinateVector ι → ℝ) (hh : ContDiff ℝ ∞ h)
    (hcomp : HasCompactSupport h) (hsub : tsupport h ⊆ S) :
    Integrable (metricLaplacian G h) (metricCoordinateMeasure G S) ∧
      (∫ p, metricLaplacian G h p ∂metricCoordinateMeasure G S) = 0 := by
  obtain ⟨hg, hgc, hgs⟩ :=
    metricGradient_contDiff_compact_of_tsupport_subset G S hS hG hpos h hh hcomp hsub
  exact metric_local_integral_covariantDivergence_eq_zero G S hS hG hpos
    (metricGradient G h) (hg.of_le (by simp)) hgc hgs

set_option backward.isDefEq.respectTransparency false in
/-- Green's identity for the actual connection Laplacian. The right-hand
integrand is the literal metric pairing of the actual two raised gradients.
Both integrability conclusions follow from actual local metric IBP. -/
theorem metricLaplacian_green_identity
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (h : CoordinateVector ι → ℝ) (hh : ContDiff ℝ ∞ h)
    (hcomp : HasCompactSupport h) (hsub : tsupport h ⊆ S)
    (f : CoordinateVector ι → ℝ) (hf : ContDiffOn ℝ 1 f S) :
    Integrable (fun p => f p * metricLaplacian G h p) (metricCoordinateMeasure G S) ∧
      Integrable (fun p => metricGradient G f p ⬝ᵥ (G p *ᵥ metricGradient G h p))
        (metricCoordinateMeasure G S) ∧
      (∫ p, f p * metricLaplacian G h p ∂metricCoordinateMeasure G S) =
        -(∫ p, metricGradient G f p ⬝ᵥ (G p *ᵥ metricGradient G h p)
          ∂metricCoordinateMeasure G S) := by
  obtain ⟨hg, hgc, hgs⟩ :=
    metricGradient_contDiff_compact_of_tsupport_subset G S hS hG hpos h hh hcomp hsub
  obtain ⟨hIleft, hIright, hIBP⟩ := metric_local_integration_by_parts G S hS hG hpos f hf
    (metricGradient G h) (hg.of_le (by simp)) hgc hgs
  have hpair : (fun p => metricGradient G f p ⬝ᵥ (G p *ᵥ metricGradient G h p))
      =ᵐ[metricCoordinateMeasure G S] (fun p => fderiv ℝ f p (metricGradient G h p)) := by
    filter_upwards [ae_mem_metricDomain G S hS] with p hp
    exact metricGradient_pairing G f p (metricGradient G h p) (hpos p hp)
  exact ⟨hIleft, hIright.congr hpair.symm,
    hIBP.trans (congrArg Neg.neg (integral_congr_ae hpair.symm))⟩

end NumStability.Analysis.Geometry.CoordinateLaplacianGreen
