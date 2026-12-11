import ComputationalMathematics.HDP.Vector.Spherical
import ComputationalMathematics.Analysis.InnerProductSpace.CoordinateProjection
import Mathlib.Probability.HasLaw
import Mathlib.Tactic

/-!
# Coordinate expectations for ambient uniform sphere realizations

Full-law transport derives coordinate-square integrability and every intermediate
projection expectation equality. The ambient realization may leave the unit
sphere on a null set. No coordinate moment or integrability assumption is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Vector.Spherical.CoordinateExpectation
open NumStability.HDP.Vector.Spherical
open NumStability.EuclideanProjection

/-- The ambient finite real Euclidean space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The actual unit sphere with its induced measurable structure. -/
abbrev S (n : ℕ) := Metric.sphere (0 : E n) 1

/-- A finite coordinate mask has the full expectation chain under any realization
of the canonical unit-sphere law. All coordinate squares are integrable and have
equal expectations; the arbitrary finite block may be empty. -/
theorem coordinate_expectation_chain
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω) (Z : Ω → E n)
    (hZ : HasLaw Z (Measure.map (fun x : S n => (x : E n))
      (@uniformUnitSphereMeasure n)) μ) (I : Finset (Fin n)) (j : Fin n) :
    (∀ i : Fin n, Integrable (fun ω => (Z ω i)^2) μ) ∧
    Integrable (fun ω => ‖coordinateMask I (Z ω)‖^2) μ ∧
    (∫ ω, ‖coordinateMask I (Z ω)‖^2 ∂μ) =
      (∫ ω, ∑ i ∈ I, (Z ω i)^2 ∂μ) ∧
    (∫ ω, ∑ i ∈ I, (Z ω i)^2 ∂μ) =
      (∑ i ∈ I, ∫ ω, (Z ω i)^2 ∂μ) ∧
    (∑ i ∈ I, ∫ ω, (Z ω i)^2 ∂μ) =
      (I.card : ℝ)*(∫ ω, (Z ω j)^2 ∂μ) := by
  let σ := @uniformUnitSphereMeasure n
  let law := Measure.map (fun x : S n => (x : E n)) σ
  have hf (i : Fin n) : Measurable (fun x : E n => (x i)^2) := by fun_prop
  have hfm (i : Fin n) : AEStronglyMeasurable (fun x : E n => (x i)^2) law :=
    (hf i).aestronglyMeasurable
  have hs (i : Fin n) : Integrable (fun x : S n => (x.val i)^2) σ := by
    simpa only [unitSphereCoordinate, pow_two] using integrable_unitSphereCoordinate_mul i i
  have hlaw (i : Fin n) : Integrable (fun x : E n => (x i)^2) law :=
    (integrable_map_measure (hfm i) measurable_subtype_coe.aemeasurable).2 (hs i)
  have hint (i : Fin n) : Integrable (fun ω => (Z ω i)^2) μ := by
    have hm : AEStronglyMeasurable (fun x : E n => (x i)^2) (μ.map Z) := by
      rw [hZ.map_eq]
      exact hfm i
    exact (integrable_map_measure hm hZ.aemeasurable).1 (by
      rw [hZ.map_eq]
      exact hlaw i)
  have htransport (i : Fin n) : (∫ ω, (Z ω i)^2 ∂μ) =
      (∫ x, unitSphereCoordinate i x^2 ∂σ) := by
    have h1 := hZ.integral_comp (hfm i)
    have h2 := integral_map measurable_subtype_coe.aemeasurable (hfm i)
    exact h1.trans h2
  have hequal (i : Fin n) : (∫ ω, (Z ω i)^2 ∂μ) = (∫ ω, (Z ω j)^2 ∂μ) := by
    rw [htransport i, htransport j]
    exact integral_sq_unitSphereCoordinate_eq i j
  have hsum : Integrable (fun ω => ∑ i ∈ I, (Z ω i)^2) μ :=
    integrable_finsetSum I (fun i _ => hint i)
  refine ⟨hint, hsum.congr (ae_of_all μ (fun ω => (coordinateMask_norm_sq I (Z ω)).symm)), ?_⟩
  refine ⟨integral_congr_ae (ae_of_all μ (fun ω => coordinateMask_norm_sq I (Z ω))), ?_, ?_⟩
  · exact integral_finsetSum I (fun i _ => hint i)
  · simp_rw [hequal]
    simp [nsmul_eq_mul]

end NumStability.HDP.Vector.Spherical.CoordinateExpectation
