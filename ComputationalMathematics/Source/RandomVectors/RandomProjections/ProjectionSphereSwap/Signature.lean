import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import ComputationalMathematics.HDP.Vector.Spherical
import Mathlib.Probability.HasLaw

/-!
# Random projection of a fixed vector versus fixed projection of a random vector

For `n > 0` and `m ≤ n`, let `E` be a random rank-`m` orthogonal projection of `ℝⁿ` whose matrix
has the canonical law, the law of the conjugates of the projection onto the first `m`
coordinates by a normalized Haar-random orthogonal matrix. Then:
* `‖E z‖²` is integrable for every `z ∈ ℝⁿ`;
* if for some `c, ε > 0` every unit vector `z` satisfies `√(E ‖E z‖²) = √(m/n)‖z‖` and, with
  probability at least `1 - 2 exp(-c ε² m)`, `(1 - ε)√(m/n)‖z‖ ≤ ‖E z‖ ≤ (1 + ε)√(m/n)‖z‖`, then
  every vector `z` satisfies the same two properties;
* for a unit vector `z`, a fixed rank-`m` projection `P₀` and a random vector `Z` with the uniform
  law on the unit sphere, defined on a possibly different probability space, `‖P₀ Z‖²` is
  integrable, `‖E z‖` and `‖P₀ Z‖` have the same law, hence the same probability of lying in any
  Borel set, and `E ‖E z‖² = E ‖P₀ Z‖²`.
-/

noncomputable section
universe u v
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.ProjectionSphereSwap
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

/-- The two-sided bound `(1 - ε)√(m/n)‖z‖ ≤ ‖P z‖ ≤ (1 + ε)√(m/n)‖z‖`. -/
def projectionBand (n m : ℕ) (P : Grassmannian n m) (ε : ℝ) (z : Euclidean n) : Prop :=
  (1 - ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖ ≤ ‖projectedVector n P.val z‖ ∧
    ‖projectedVector n P.val z‖ ≤ (1 + ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖

/-- The root mean square of `‖E z‖` equals `√(m/n)‖z‖`. -/
def rmsEquality {Ω : Type u} [MeasurableSpace Ω]
    (n m : ℕ) (μ : Measure Ω) (E : Ω → Grassmannian n m) (z : Euclidean n) : Prop :=
  Real.sqrt (∫ ω, ‖projectedVector n (E ω).val z‖ ^ 2 ∂μ) =
    Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖

/-- Integrability of `‖E z‖²`, the extension of the root-mean-square identity and of the
two-sided bound from unit vectors to all vectors, and, for a fixed unit vector `z`, a fixed
projection `P₀` and a uniform random unit vector `Z` on separate probability spaces, equality of
the laws and of the second moments of `‖E z‖` and `‖P₀ Z‖`. -/
def projectionSphereSwapStatement : Prop :=
  ∀ (n m : ℕ) (_hn : 0 < n) (hmn : m ≤ n)
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Grassmannian n m),
    Measurable E → HasLaw (fun ω => (E ω).val) (canonicalProjectionLaw n m hmn) μ →
      (∀ z : Euclidean n, Integrable (fun ω => ‖projectedVector n (E ω).val z‖ ^ 2) μ) ∧
      (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
        (∀ z : Euclidean n, ‖z‖ = 1 →
          rmsEquality n m μ E z ∧
            1 - 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) ≤
              μ.real {ω | projectionBand n m (E ω) ε z}) →
        ∀ z : Euclidean n,
          rmsEquality n m μ E z ∧
            1 - 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) ≤
              μ.real {ω | projectionBand n m (E ω) ε z}) ∧
      (∀ (z : Euclidean n), ‖z‖ = 1 → ∀ P₀ : Grassmannian n m,
        ∀ (Ω' : Type v) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
          (Z : Ω' → Euclidean n),
          Measurable Z → HasLaw Z (uniformSphereLaw n) ν →
            Integrable (fun ω' => ‖projectedVector n P₀.val (Z ω')‖ ^ 2) ν ∧
            Measure.map (fun ω => ‖projectedVector n (E ω).val z‖) μ =
              Measure.map (fun ω' => ‖projectedVector n P₀.val (Z ω')‖) ν ∧
            (∀ B : Set ℝ, MeasurableSet B →
              μ {ω | ‖projectedVector n (E ω).val z‖ ∈ B} =
                ν {ω' | ‖projectedVector n P₀.val (Z ω')‖ ∈ B}) ∧
            (∫ ω, ‖projectedVector n (E ω).val z‖ ^ 2 ∂μ) =
              (∫ ω', ‖projectedVector n P₀.val (Z ω')‖ ^ 2 ∂ν))

end NumStability.HDP.Contract.ProjectionSphereSwap
