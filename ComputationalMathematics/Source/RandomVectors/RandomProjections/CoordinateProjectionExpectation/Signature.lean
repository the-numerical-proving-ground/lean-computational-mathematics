import ComputationalMathematics.HDP.Vector.Spherical
import ComputationalMathematics.Analysis.InnerProductSpace.CoordinateProjection
import Mathlib.Probability.HasLaw

/-!
# Expected squared norm of a coordinate projection of a uniform unit vector

Let `Z` be a random vector in `ℝⁿ`, `n > 0`, whose law is the normalized surface measure of
the unit sphere viewed in the ambient space (so `Z` may leave the sphere on a null set), and
let `I` be the set of the first `m ≤ n` coordinates. Let `P_I` keep the coordinates in `I`
and set the others to zero. Every squared coordinate of `Z` and `‖P_I Z‖²` are integrable, and
`E ‖P_I Z‖² = E ∑_{i ∈ I} Z_i² = ∑_{i ∈ I} E Z_i² = m · E Z_{i₀}²`, where `i₀` is the first
coordinate. The cases `m = 0` and `n = 1` are included.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.CoordinateProjectionExpectation
open NumStability.EuclideanProjection

/-- The Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The normalized surface measure of the unit sphere of `ℝⁿ`, as a measure on `ℝⁿ`. -/
def uniformSphereLaw (n : ℕ) : Measure (Euclidean n) :=
  Measure.map (fun x : Metric.sphere (0 : Euclidean n) 1 => (x : Euclidean n))
    (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n)

/-- For a uniform random unit vector `Z` and the block `I` of the first `m` coordinates, the
squared coordinates and `‖P_I Z‖²` are integrable and
`E ‖P_I Z‖² = E ∑_{i ∈ I} Z_i² = ∑_{i ∈ I} E Z_i² = m · E Z_{i₀}²`. -/
def coordinateProjectionExpectationStatement : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n)
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Euclidean n),
    Measurable Z → HasLaw Z (uniformSphereLaw n) μ →
      let I := firstCoordinates n m hmn
      (∀ i : Fin n, Integrable (fun ω => (Z ω i) ^ 2) μ) ∧
      Integrable (fun ω => ‖coordinateMask I (Z ω)‖ ^ 2) μ ∧
      (∫ ω, ‖coordinateMask I (Z ω)‖ ^ 2 ∂μ) =
        (∫ ω, ∑ i ∈ I, (Z ω i) ^ 2 ∂μ) ∧
      (∫ ω, ∑ i ∈ I, (Z ω i) ^ 2 ∂μ) =
        (∑ i ∈ I, ∫ ω, (Z ω i) ^ 2 ∂μ) ∧
      (∑ i ∈ I, ∫ ω, (Z ω i) ^ 2 ∂μ) =
        (m : ℝ) * (∫ ω, (Z ω (⟨0, hn⟩ : Fin n)) ^ 2 ∂μ)

end NumStability.HDP.Contract.CoordinateProjectionExpectation
