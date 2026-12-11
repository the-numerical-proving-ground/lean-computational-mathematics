import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import ComputationalMathematics.HDP.Vector.Spherical
import Mathlib.Probability.HasLaw

/-!
# Second moments of uniform unit vectors and of random projections

For `n > 0` and `m ≤ n`, let `Z` be a random vector on any probability space whose law is the
normalized surface measure of the unit sphere of `ℝⁿ`, let `I` be the set of the first `m`
coordinates, `P_I` the coordinate projection onto them, and `i₀` the first coordinate. Then:
* almost surely `‖Z‖² = ∑ᵢ Zᵢ² = 1`;
* each `Zᵢ²` is integrable with mean `1/n`;
* `‖Z‖²` and `∑ᵢ Zᵢ²` are integrable and `1 = E ‖Z‖² = E ∑ᵢ Zᵢ² = ∑ᵢ E Zᵢ² = n · E Z_{i₀}²`;
* `‖P_I Z‖²` and `∑_{i ∈ I} Zᵢ²` are integrable and
  `E ‖P_I Z‖² = E ∑_{i ∈ I} Zᵢ² = ∑_{i ∈ I} E Zᵢ² = m · E Z_{i₀}² = m/n`;
* for every fixed rank-`m` orthogonal projection `P₀`, `‖P₀ Z‖²` is integrable with mean `m/n`.
Moreover, for a random rank-`m` projection `E` with the canonical law on any probability space
and every `z ∈ ℝⁿ`, `‖E z‖²` is integrable, `E ‖E z‖² = (m/n)‖z‖²` and
`√(E ‖E z‖²) = √(m/n)‖z‖`.
-/

noncomputable section
universe u v
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.SphereCoordinateSecondMoments
open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.EuclideanProjection

/-- The Borel σ-algebra on rank-`m` projection matrices, from the matrix entries. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- The law of the conjugates of the projection onto the first `m` coordinates by a normalized
Haar-random orthogonal matrix. -/
def canonicalProjectionLaw (n m : ℕ) (hmn : m ≤ n) : Measure (RealMatrix n) :=
  NumStability.HDP.Matrix.Projection.haarProjectionLaw (firstCoordinates n m hmn)

/-- The normalized surface measure of the unit sphere of `ℝⁿ`, as a measure on `ℝⁿ`. -/
def uniformSphereLaw (n : ℕ) : Measure (Euclidean n) :=
  Measure.map (fun x : Metric.sphere (0 : Euclidean n) 1 => (x : Euclidean n))
    (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n)

/-- The chains of second-moment identities for a uniform unit vector and for its projection onto
the first `m` coordinates, the second moment of a fixed projection of it, and the second moment
and root mean square of a random projection applied to a fixed vector. -/
def sphereCoordinateSecondMomentsStatement : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n),
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → Euclidean n),
      Measurable Z → HasLaw Z (uniformSphereLaw n) μ →
        let i₀ : Fin n := ⟨0, hn⟩
        let I := firstCoordinates n m hmn
        (∀ᵐ ω ∂μ, ‖Z ω‖ ^ 2 = 1 ∧ (∑ i : Fin n, (Z ω i) ^ 2) = 1) ∧
        (∀ i : Fin n, Integrable (fun ω => (Z ω i) ^ 2) μ ∧
          (∫ ω, (Z ω i) ^ 2 ∂μ) = 1 / (n : ℝ)) ∧
        Integrable (fun ω => ‖Z ω‖ ^ 2) μ ∧
        Integrable (fun ω => ∑ i : Fin n, (Z ω i) ^ 2) μ ∧
        (1 : ℝ) = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ∧
        (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = (∫ ω, ∑ i : Fin n, (Z ω i) ^ 2 ∂μ) ∧
        (∫ ω, ∑ i : Fin n, (Z ω i) ^ 2 ∂μ) =
          (∑ i : Fin n, ∫ ω, (Z ω i) ^ 2 ∂μ) ∧
        (∑ i : Fin n, ∫ ω, (Z ω i) ^ 2 ∂μ) =
          (n : ℝ) * (∫ ω, (Z ω i₀) ^ 2 ∂μ) ∧
        Integrable (fun ω => ‖coordinateMask I (Z ω)‖ ^ 2) μ ∧
        Integrable (fun ω => ∑ i ∈ I, (Z ω i) ^ 2) μ ∧
        (∫ ω, ‖coordinateMask I (Z ω)‖ ^ 2 ∂μ) =
          (∫ ω, ∑ i ∈ I, (Z ω i) ^ 2 ∂μ) ∧
        (∫ ω, ∑ i ∈ I, (Z ω i) ^ 2 ∂μ) =
          (∑ i ∈ I, ∫ ω, (Z ω i) ^ 2 ∂μ) ∧
        (∑ i ∈ I, ∫ ω, (Z ω i) ^ 2 ∂μ) =
          (m : ℝ) * (∫ ω, (Z ω i₀) ^ 2 ∂μ) ∧
        (m : ℝ) * (∫ ω, (Z ω i₀) ^ 2 ∂μ) = (m : ℝ) / (n : ℝ) ∧
        (∀ P₀ : Grassmannian n m,
          Integrable (fun ω => ‖projectedVector n P₀.val (Z ω)‖ ^ 2) μ ∧
          (∫ ω, ‖projectedVector n P₀.val (Z ω)‖ ^ 2 ∂μ) = (m : ℝ) / (n : ℝ))) ∧
    (∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (E : Ω → Grassmannian n m),
      Measurable E → HasLaw (fun ω => (E ω).val) (canonicalProjectionLaw n m hmn) μ →
        ∀ z : Euclidean n,
          Integrable (fun ω => ‖projectedVector n (E ω).val z‖ ^ 2) μ ∧
          (∫ ω, ‖projectedVector n (E ω).val z‖ ^ 2 ∂μ) =
            ((m : ℝ) / (n : ℝ)) * ‖z‖ ^ 2 ∧
          Real.sqrt (∫ ω, ‖projectedVector n (E ω).val z‖ ^ 2 ∂μ) =
            Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖)

end NumStability.HDP.Contract.SphereCoordinateSecondMoments
