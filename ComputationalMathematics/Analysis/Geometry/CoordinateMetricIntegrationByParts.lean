import ComputationalMathematics.Analysis.Geometry.OpenCoordinateWeightedIBP
import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantDivergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual metric density and local connection-divergence IBP

The density is the actual square root
of the determinant of the metric matrix. Its regularity follows from the
finite determinant polynomial and the square-root chain rule; its positivity
follows from actual positive definiteness. The actual covariant derivative's
trace agrees with the actual weighted divergence on the open metric domain.
The literal restricted coordinate-basis Haar density measure then satisfies
local divergence zero and integration by parts, with integrability derived.
No density regularity, divergence identity, extension or IBP profile is an
input. All finite coordinate dimensions including zero and original norms
are retained. Actual atlas transport/global manifold integration is separate.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Measure Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts

open CoordinateKoszul CoordinateCovariantDivergence OpenCoordinateWeightedIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section GenericDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}

/-- The literal square-root determinant function, with no regularity field. -/
def metricDensity (G : E → Matrix ι ι ℝ) (x : E) : ℝ := Real.sqrt (G x).det

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite determinant polynomial preserves smoothness, for an
arbitrary original real normed domain and the canonical matrix norm. -/
theorem det_contDiffOn (G : E → Matrix ι ι ℝ) (S : Set E)
    (hG : ContDiffOn ℝ n G S) : ContDiffOn ℝ n (fun p => (G p).det) S := by
  have he (i j : ι) : ContDiffOn ℝ n (fun p => G p i j) S :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hG i) j
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _hσ
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro i _hi
  exact he (σ i) i

set_option backward.isDefEq.respectTransparency false in
/-- Actual positive definiteness supplies the square-root nonvanishing
condition, so no density-regularity premise is needed. -/
theorem sqrt_det_contDiffOn (G : E → Matrix ι ι ℝ) (S : Set E)
    (hG : ContDiffOn ℝ n G S) (hpos : ∀ p ∈ S, (G p).PosDef) :
    ContDiffOn ℝ n (metricDensity G) S :=
  (det_contDiffOn G S hG).sqrt (fun p hp => (hpos p hp).det_pos.ne')

end GenericDensity

/-- The actual metric coordinate measure in the same standard coordinates
as the metric matrix and the constructed connection. -/
def metricCoordinateMeasure (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) : Measure (CoordinateVector ι) :=
  localCoordinateMeasure (Pi.basisFun ℝ ι) S (metricDensity G)

set_option backward.isDefEq.respectTransparency false in
/-- Actual local smoothness and positive definiteness give the connection's
weighted-divergence identity on the metric domain. -/
theorem covariantDivergence_eq_weighted_of_mem
    (G : CoordinateVector ι → Matrix ι ι ℝ) (V : CoordinateVector ι → CoordinateVector ι)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef) (hV : ContDiff ℝ 1 V)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    covariantDivergence G V p = EuclideanWeightedDivergence.weightedDivergence (metricDensity G) V p := by
  have hdiff : DifferentiableAt ℝ G p :=
    (hG.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hsymm : ∀ᶠ q in 𝓝 p, (G q).IsSymm := by
    filter_upwards [hS.mem_nhds hp] with q hq
    change (G q).transpose = G q
    have h := (hpos q hq).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact covariantDivergence_eq_weightedDivergence G V p hdiff
    (hV.differentiable_one p) (hpos p hp) hsymm

private theorem ae_mem_metricCoordinateMeasure
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι)) (hS : IsOpen S) :
    ∀ᵐ p ∂metricCoordinateMeasure G S, p ∈ S :=
  (withDensity_absolutelyContinuous ((Pi.basisFun ℝ ι).addHaar.restrict S)
    (fun p => ENNReal.ofReal (metricDensity G p))).ae_le (ae_restrict_mem hS.measurableSet)

set_option backward.isDefEq.respectTransparency false in
/-- The literal covariant-divergence trace of the actual metric connection
is genuinely integrable and has zero integral for the actual metric measure. -/
theorem metric_local_integral_covariantDivergence_eq_zero
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (V : CoordinateVector ι → CoordinateVector ι) (hV : ContDiff ℝ 1 V)
    (hcomp : HasCompactSupport V) (hsub : tsupport V ⊆ S) :
    Integrable (covariantDivergence G V) (metricCoordinateMeasure G S) ∧
      (∫ p, covariantDivergence G V p ∂metricCoordinateMeasure G S) = 0 := by
  have hρ : ContDiffOn ℝ 1 (metricDensity G) S :=
    sqrt_det_contDiffOn (n := 1) G S (hG.of_le (by simp)) hpos
  have hρpos (p : CoordinateVector ι) (hp : p ∈ S) : 0 < metricDensity G p :=
    Real.sqrt_pos.mpr (hpos p hp).det_pos
  obtain ⟨hI, hzero⟩ := local_integral_weightedDivergence_eq_zero
    (Pi.basisFun ℝ ι) S hS (metricDensity G) V hρ hρpos hV hcomp hsub
  have hae : covariantDivergence G V =ᵐ[metricCoordinateMeasure G S]
      EuclideanWeightedDivergence.weightedDivergence (metricDensity G) V := by
    filter_upwards [ae_mem_metricCoordinateMeasure G S hS] with p hp
    exact covariantDivergence_eq_weighted_of_mem G V S hS hG hpos hV p hp
  exact ⟨hI.congr hae.symm, (integral_congr_ae hae).trans hzero⟩

set_option backward.isDefEq.respectTransparency false in
/-- Genuine local IBP for the constructed connection and its own actual
sqrt-det coordinate measure. Both integrability conclusions are derived.
The scalar test function need only be C1 on the actual open metric domain. -/
theorem metric_local_integration_by_parts
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (f : CoordinateVector ι → ℝ) (hf : ContDiffOn ℝ 1 f S)
    (V : CoordinateVector ι → CoordinateVector ι) (hV : ContDiff ℝ 1 V)
    (hcomp : HasCompactSupport V) (hsub : tsupport V ⊆ S) :
    Integrable (fun p => f p * covariantDivergence G V p) (metricCoordinateMeasure G S) ∧
      Integrable (fun p => fderiv ℝ f p (V p)) (metricCoordinateMeasure G S) ∧
      (∫ p, f p * covariantDivergence G V p ∂metricCoordinateMeasure G S) =
        -(∫ p, fderiv ℝ f p (V p) ∂metricCoordinateMeasure G S) := by
  have hρ : ContDiffOn ℝ 1 (metricDensity G) S :=
    sqrt_det_contDiffOn (n := 1) G S (hG.of_le (by simp)) hpos
  have hρpos (p : CoordinateVector ι) (hp : p ∈ S) : 0 < metricDensity G p :=
    Real.sqrt_pos.mpr (hpos p hp).det_pos
  obtain ⟨hIleft, hIright, hIBP⟩ := local_weighted_integration_by_parts
    (Pi.basisFun ℝ ι) S hS (metricDensity G) f V hρ hf hρpos hV hcomp hsub
  have hae : (fun p => f p * covariantDivergence G V p) =ᵐ[metricCoordinateMeasure G S]
      (fun p => f p * EuclideanWeightedDivergence.weightedDivergence (metricDensity G) V p) := by
    filter_upwards [ae_mem_metricCoordinateMeasure G S hS] with p hp
    exact congrArg (fun t => f p * t)
      (covariantDivergence_eq_weighted_of_mem G V S hS hG hpos hV p hp)
  exact ⟨hIleft.congr hae.symm, hIright, (integral_congr_ae hae).trans hIBP⟩

end NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
