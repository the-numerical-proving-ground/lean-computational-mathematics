import ComputationalMathematics.Geometry.Manifold.BasisChartCoordinates
import ComputationalMathematics.Analysis.Geometry.CoordinateCoefficientRegularity
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricGradient
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricIntegrationByParts
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact chart ellipticity in the original coordinate norm

The divergence-form coefficient is the actual square-root determinant times
inverse Gram matrix. Smoothness and positive definiteness give positive
quadratic forms. Compactness supplies positive uniform density and coercivity
bounds, together with coefficient and first-derivative bounds in the existing
coordinate norms. Homogeneity extends the unit-sphere bounds to every vector.

The final theorem specializes these facts to the actual Riemannian basis Gram
matrix. Empty compact sets and zero-dimensional coordinate spaces are included.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.FiniteModelChartEllipticity

open BasisChartCoordinates
open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateCoefficientRegularity
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts

section Coordinate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual divergence-form coefficient; no independent operator is chosen. -/
def ellipticMatrix (G : CoordinateVector ι → Matrix ι ι ℝ)
    (z : CoordinateVector ι) : Matrix ι ι ℝ := metricDensity G z • (G z)⁻¹

/-- These actual coefficients multiply the actual differential to the literal density-weighted gradient used in the chart equation. -/
theorem ellipticMatrix_mul_differential
    (G : CoordinateVector ι → Matrix ι ι ℝ) (ψ : CoordinateVector ι → ℝ)
    (z : CoordinateVector ι) :
    ellipticMatrix G z *ᵥ differentialCoordinates ψ z = metricDensity G z • metricGradient G ψ z :=
  Matrix.smul_mulVec (metricDensity G z) ((G z)⁻¹) (differentialCoordinates ψ z)

/-- The literal quadratic form, evaluated with the original coordinate vectors. -/
def metricQuadratic (G : CoordinateVector ι → Matrix ι ι ℝ)
    (z ξ : CoordinateVector ι) : ℝ := ξ ⬝ᵥ (ellipticMatrix G z *ᵥ ξ)

set_option backward.isDefEq.respectTransparency false in
/-- Actual determinant/sqrt/inverse-entry calculus proves smoothness of the actual coefficients. -/
theorem ellipticMatrix_contDiffOn
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef) :
    ContDiffOn ℝ ∞ (ellipticMatrix G) S := by
  have hρ : ContDiffOn ℝ ∞ (metricDensity G) S := sqrt_det_contDiffOn G S hG hpos
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun z => metricDensity G z * (G z)⁻¹ i j) S
  exact hρ.mul (inverse_metric_entry_contDiffOn G S hG hpos i j)

/-- Genuine positive definiteness of the actual inverse matrix gives strict quadratic positivity. -/
theorem metricQuadratic_pos
    (G : CoordinateVector ι → Matrix ι ι ℝ) (z ξ : CoordinateVector ι)
    (hpos : (G z).PosDef) (hξ : ξ ≠ 0) : 0 < metricQuadratic G z ξ := by
  have hρ : 0 < metricDensity G z := Real.sqrt_pos.mpr hpos.det_pos
  have hi : 0 < ξ ⬝ᵥ ((G z)⁻¹ *ᵥ ξ) := by
    simpa only [star_trivial] using hpos.inv.dotProduct_mulVec_pos hξ
  simpa only [metricQuadratic, ellipticMatrix, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] using mul_pos hρ hi

private theorem metricQuadratic_smul
    (G : CoordinateVector ι → Matrix ι ι ℝ) (z ξ : CoordinateVector ι) (c : ℝ) :
    metricQuadratic G z (c • ξ) = c ^ 2 * metricQuadratic G z ξ := by
  simp only [metricQuadratic, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem quadratic_continuousOn_product
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef) (hKS : K ⊆ S) :
    ContinuousOn (fun p : CoordinateVector ι × CoordinateVector ι => metricQuadratic G p.1 p.2)
      (K ×ˢ Metric.sphere (0 : CoordinateVector ι) 1) := by
  have hA := ellipticMatrix_contDiffOn G S hG hpos
  have he (i j : ι) : ContinuousOn
      (fun p : CoordinateVector ι × CoordinateVector ι => ellipticMatrix G p.1 i j)
      (K ×ˢ Metric.sphere (0 : CoordinateVector ι) 1) :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j).continuousOn.comp
      continuous_fst.continuousOn (fun p hp => hKS hp.1)
  have hv (i : ι) : Continuous (fun p : CoordinateVector ι × CoordinateVector ι => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  change ContinuousOn (fun p : CoordinateVector ι × CoordinateVector ι =>
    ∑ i, p.2 i * ∑ j, ellipticMatrix G p.1 i j * p.2 j) _
  apply continuousOn_finsetSum
  intro i _hi
  apply (hv i).continuousOn.mul
  apply continuousOn_finsetSum
  intro j _hj
  exact (he i j).mul (hv j).continuousOn

set_option backward.isDefEq.respectTransparency false in
private theorem quadratic_compact_bounds
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ c B : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ ξ : CoordinateVector ι,
      c * ‖ξ‖ ^ 2 ≤ metricQuadratic G z ξ ∧ metricQuadratic G z ξ ≤ B * ‖ξ‖ ^ 2 := by
  let P := K ×ˢ Metric.sphere (0 : CoordinateVector ι) 1
  have hP : IsCompact P := hK.prod (isCompact_sphere 0 1)
  have hQ : ContinuousOn (fun p : CoordinateVector ι × CoordinateVector ι =>
      metricQuadratic G p.1 p.2) P := quadratic_continuousOn_product G S K hG hpos hKS
  have hpositive : ∀ p ∈ P, 0 < metricQuadratic G p.1 p.2 := by
    intro p hp
    have hnorm : ‖p.2‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
    have hn : p.2 ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact metricQuadratic_pos G p.1 p.2 (hpos p.1 (hKS hp.1)) hn
  obtain ⟨c, hc, hmin⟩ := hP.exists_forall_le' hQ hpositive
  obtain ⟨B, hmax⟩ := hP.exists_bound_of_continuousOn hQ
  refine ⟨c, B, hc, ?_⟩
  intro z hz ξ
  by_cases hξ : ξ = 0
  · subst ξ
    simp [metricQuadratic]
  · let η : CoordinateVector ι := (‖ξ‖⁻¹ : ℝ) • ξ
    have hη : η ∈ Metric.sphere (0 : CoordinateVector ι) 1 := by
      change dist η 0 = 1
      rw [dist_zero_right]
      exact norm_smul_inv_norm hξ
    have hrec : ‖ξ‖ • η = ξ := by
      change ‖ξ‖ • ((‖ξ‖⁻¹ : ℝ) • ξ) = ξ
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul]
    have hscale : metricQuadratic G z ξ = ‖ξ‖ ^ 2 * metricQuadratic G z η := by
      calc
        _ = metricQuadratic G z (‖ξ‖ • η) := congrArg (metricQuadratic G z) hrec.symm
        _ = _ := metricQuadratic_smul G z η ‖ξ‖
    have hlo : c ≤ metricQuadratic G z η := hmin (z, η) ⟨hz, hη⟩
    have hhi : metricQuadratic G z η ≤ B :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hmax (z, η) ⟨hz, hη⟩)
    constructor
    · calc
        c * ‖ξ‖ ^ 2 = ‖ξ‖ ^ 2 * c := mul_comm _ _
        _ ≤ ‖ξ‖ ^ 2 * metricQuadratic G z η := mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
        _ = _ := hscale.symm
    · calc
        _ = ‖ξ‖ ^ 2 * metricQuadratic G z η := hscale
        _ ≤ ‖ξ‖ ^ 2 * B := mul_le_mul_of_nonneg_left hhi (sq_nonneg _)
        _ = _ := mul_comm _ _

set_option backward.isDefEq.respectTransparency false in
/-- Compactness derives genuine positive density/coercivity and coefficient/derivative bounds in the unchanged coordinate norms. -/
theorem exists_compact_ellipticity_bounds
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ z ∈ K,
      c ≤ metricDensity G z ∧ metricDensity G z ≤ C ∧
      ‖ellipticMatrix G z‖ ≤ C ∧ ‖fderiv ℝ (ellipticMatrix G) z‖ ≤ C ∧
      ∀ ξ : CoordinateVector ι, c * ‖ξ‖ ^ 2 ≤ metricQuadratic G z ξ ∧
        metricQuadratic G z ξ ≤ C * ‖ξ‖ ^ 2 := by
  have hρ : ContDiffOn ℝ ∞ (metricDensity G) S := sqrt_det_contDiffOn G S hG hpos
  have hA := ellipticMatrix_contDiffOn G S hG hpos
  obtain ⟨d, hd, hdensity⟩ := hK.exists_forall_le' (hρ.continuousOn.mono hKS)
    (fun z hz => Real.sqrt_pos.mpr (hpos z (hKS hz)).det_pos)
  obtain ⟨c, Bq, hc, hquad⟩ := quadratic_compact_bounds G S K hG hpos hK hKS
  obtain ⟨Br, hr⟩ := hK.exists_bound_of_continuousOn (hρ.continuousOn.mono hKS)
  obtain ⟨BA, hBA⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hKS)
  obtain ⟨BD, hBD⟩ := hK.exists_bound_of_continuousOn
    ((hA.continuousOn_fderiv_of_isOpen hS (by simp)).mono hKS)
  let C : ℝ := 1 + |Br| + |BA| + |BD| + |Bq|
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [abs_nonneg Br, abs_nonneg BA, abs_nonneg BD, abs_nonneg Bq]
  have hrC : Br ≤ C := by
    dsimp [C]
    linarith [le_abs_self Br, abs_nonneg BA, abs_nonneg BD, abs_nonneg Bq]
  have hAC : BA ≤ C := by
    dsimp [C]
    linarith [le_abs_self BA, abs_nonneg Br, abs_nonneg BD, abs_nonneg Bq]
  have hDC : BD ≤ C := by
    dsimp [C]
    linarith [le_abs_self BD, abs_nonneg Br, abs_nonneg BA, abs_nonneg Bq]
  have hqC : Bq ≤ C := by
    dsimp [C]
    linarith [le_abs_self Bq, abs_nonneg Br, abs_nonneg BA, abs_nonneg BD]
  refine ⟨min d c, C, lt_min hd hc, hC, ?_⟩
  intro z hz
  refine ⟨(min_le_left d c).trans (hdensity z hz), ?_, (hBA z hz).trans hAC,
    (hBD z hz).trans hDC, ?_⟩
  · have hnorm : |metricDensity G z| ≤ Br := by
      simpa only [Real.norm_eq_abs] using hr z hz
    exact (le_abs_self _).trans (hnorm.trans hrC)
  · intro ξ
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right d c) (sq_nonneg _)).trans (hquad z hz ξ).1,
      (hquad z hz ξ).2.trans (mul_le_mul_of_nonneg_right hqC (sq_nonneg _))⟩

end Coordinate

section ActualChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Genuine actual Gram smoothness and positivity discharge all generic ellipticity inputs on every compact subchart. -/
theorem actual_basisChart_ellipticity (e : Module.Basis ι ℝ E) (a : M)
    (K : Set (CoordinateVector ι)) (hK : IsCompact K) (hKS : K ⊆ basisChartTarget e a) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ z ∈ K,
      c ≤ metricDensity (basisCoordinateMetric g e a) z ∧
      metricDensity (basisCoordinateMetric g e a) z ≤ C ∧
      ‖ellipticMatrix (basisCoordinateMetric g e a) z‖ ≤ C ∧
      ‖fderiv ℝ (ellipticMatrix (basisCoordinateMetric g e a)) z‖ ≤ C ∧
      ∀ ξ : CoordinateVector ι,
        c * ‖ξ‖ ^ 2 ≤ metricQuadratic (basisCoordinateMetric g e a) z ξ ∧
        metricQuadratic (basisCoordinateMetric g e a) z ξ ≤ C * ‖ξ‖ ^ 2 :=
  exists_compact_ellipticity_bounds (basisCoordinateMetric g e a) (basisChartTarget e a) K
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) hK hKS

end ActualChart
end NumStability.Geometry.Manifold.FiniteModelChartEllipticity
