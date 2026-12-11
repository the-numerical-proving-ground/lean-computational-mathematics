import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionSphereSwap.Signature
/-! # Random projection versus random unit vector, with lengths in coordinates

This is the exchange between a random projection of a fixed vector and a fixed projection of a
uniform random unit vector, with the length of `P z` computed from the entries of `P` and `z`
and with laws stated as image measures. For `n > 0` and `m ≤ n`, let `E` be a random rank-`m`
projection whose matrix has the canonical law. Then `|E z|²` is integrable for every `z`; if,
for some `c, ε > 0`, every unit vector `z` satisfies the root-mean-square identity
`√(E |E z|²) = √(m/n)‖z‖` and the two-sided bound `(1 ± ε)√(m/n)‖z‖` with probability at least
`1 - 2 exp(-c ε² m)`, then every vector does; and for a unit vector `z`, a fixed rank-`m`
projection `P₀` and a uniform random unit vector `Z` on another probability space, `|P₀ Z|²` is
integrable and `|E z|` and `|P₀ Z|` have the same law, the same probability of lying in any Borel
set and the same second moment.
-/

noncomputable section
universe u v
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.ProjectionSphereSwapCoordinates
open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.EuclideanProjection

/-- The Borel σ-algebra on rank-`m` projection matrices, from the matrix entries. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- The Euclidean length of `A z`, computed from the entries of `A` and `z`. -/
def projectedLength (n : ℕ) (A : RealMatrix n) (z : Euclidean n) : ℝ :=
  Real.sqrt (∑ i : Fin n, (∑ j : Fin n, A i j * WithLp.ofLp z j) ^ 2)

/-- The two-sided bound `(1 - ε)√(m/n)‖z‖ ≤ |P z| ≤ (1 + ε)√(m/n)‖z‖`, with `|P z|` computed in
coordinates. -/
def projectionBand (n m : ℕ) (P : Grassmannian n m) (ε : ℝ) (z : Euclidean n) : Prop :=
  (1 - ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖ ≤ projectedLength n P.val z ∧
    projectedLength n P.val z ≤ (1 + ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖

/-- The root mean square of `|E z|`, computed in coordinates, equals `√(m/n)‖z‖`. -/
def rmsEquality {Ω : Type u} [MeasurableSpace Ω]
    (n m : ℕ) (μ : Measure Ω) (E : Ω → Grassmannian n m) (z : Euclidean n) : Prop :=
  Real.sqrt (∫ ω, projectedLength n (E ω).val z ^ 2 ∂μ) =
    Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖

/-- Integrability of `|E z|²`, the extension of the root-mean-square identity and of the
two-sided bound from unit vectors to all vectors, and, for a fixed unit vector `z`, a fixed
projection `P₀` and a uniform random unit vector `Z` on separate probability spaces, equality of
the laws and of the second moments of `|E z|` and `|P₀ Z|`. -/
def Statement : Prop :=
  ∀ (n m : ℕ) (_hn : 0 < n) (hmn : m ≤ n)
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Grassmannian n m),
    Measurable E → Measure.map (fun ω => (E ω).val) μ = ProjectionSphereSwap.canonicalProjectionLaw n m hmn →
      (∀ z : Euclidean n, Integrable (fun ω => projectedLength n (E ω).val z ^ 2) μ) ∧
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
          Measurable Z → Measure.map Z ν = ProjectionSphereSwap.uniformSphereLaw n →
            Integrable (fun ω' => projectedLength n P₀.val (Z ω') ^ 2) ν ∧
            Measure.map (fun ω => projectedLength n (E ω).val z) μ =
              Measure.map (fun ω' => projectedLength n P₀.val (Z ω')) ν ∧
            (∀ B : Set ℝ, MeasurableSet B →
              μ {ω | projectedLength n (E ω).val z ∈ B} =
                ν {ω' | projectedLength n P₀.val (Z ω') ∈ B}) ∧
            (∫ ω, projectedLength n (E ω).val z ^ 2 ∂μ) =
              (∫ ω', projectedLength n P₀.val (Z ω') ^ 2 ∂ν))

end NumStability.HDP.Contract.ProjectionSphereSwapCoordinates
