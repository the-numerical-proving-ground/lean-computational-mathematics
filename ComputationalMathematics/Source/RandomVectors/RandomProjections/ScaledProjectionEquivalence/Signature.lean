import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import Mathlib.Probability.HasLaw

/-!
# Scaled projections: deterministic equivalences and probability bounds

Deterministic part: for `0 < m ≤ n`, a rank-`m` orthogonal projection `P` and `ε > 0`, the bound
`(1 - ε)‖z‖ ≤ ‖√(n/m) P z‖ ≤ (1 + ε)‖z‖` is equivalent to
`(1 - ε)√(m/n)‖z‖ ≤ ‖P z‖ ≤ (1 + ε)√(m/n)‖z‖`. For a finite set `X`, the map `√(n/m) P`
multiplies all pairwise distances of `X` by a factor in `[1 - ε, 1 + ε]` exactly when all
differences in `X - X` satisfy the scaled bound, and exactly when they satisfy the unscaled one.

Probabilistic part: there are constants `c₀, C > 0` with `C ≥ 4/c₀` such that for every random
projection with the canonical law, every set of `N ≥ 1` points and every `ε > 0`: the difference
set has at most `N²` elements; each fixed vector satisfies the unscaled bound with probability at
least `1 - 2 exp(-c₀ ε² m)`; the pairwise and the difference events coincide; by the union bound
the difference event has probability at least `1 - |X - X| · 2 exp(-c₀ ε² m)`, which is at least
`1 - N² · 2 exp(-c₀ ε² m)`; and if `m ≥ C ε⁻² log N`, both events have probability at least
`1 - 2 exp(-c₀ ε² m / 2)`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.ScaledProjectionEquivalence
open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.EuclideanProjection

/-- The Borel σ-algebra on rank-`m` projection matrices, from the matrix entries. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- The law of the conjugates of the projection onto the first `m` coordinates by a normalized
Haar-random orthogonal matrix. -/
def canonicalProjectionLaw (n m : ℕ) (hmn : m ≤ n) : Measure (RealMatrix n) :=
  NumStability.HDP.Matrix.Projection.haarProjectionLaw (firstCoordinates n m hmn)

/-- The set of differences `x - y` with `x, y ∈ X`. -/
def differenceSet {n : ℕ} (X : Finset (Euclidean n)) : Finset (Euclidean n) := by
  classical
  exact (X.product X).image (fun xy => xy.1 - xy.2)

/-- The two-sided bound `(1 - ε)√(m/n)‖z‖ ≤ ‖P z‖ ≤ (1 + ε)√(m/n)‖z‖`. -/
def projectionBand (n m : ℕ) (P : Grassmannian n m) (ε : ℝ) (z : Euclidean n) : Prop :=
  (1 - ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖ ≤ ‖projectedVector n P.val z‖ ∧
    ‖projectedVector n P.val z‖ ≤ (1 + ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖

/-- The two-sided bound `(1 - ε)‖z‖ ≤ ‖√(n/m) P z‖ ≤ (1 + ε)‖z‖`. -/
def scaledBand (n m : ℕ) (P : Grassmannian n m) (ε : ℝ) (z : Euclidean n) : Prop :=
  (1 - ε) * ‖z‖ ≤ ‖scaledProjection n m P z‖ ∧
    ‖scaledProjection n m P z‖ ≤ (1 + ε) * ‖z‖

/-- Every difference of two points of `X` satisfies `projectionBand`. -/
def allProjectionDifferences (n m : ℕ) (P : Grassmannian n m) (ε : ℝ)
    (X : Finset (Euclidean n)) : Prop :=
  ∀ z ∈ differenceSet X, projectionBand n m P ε z

/-- Every difference of two points of `X` satisfies `scaledBand`. -/
def allScaledDifferences (n m : ℕ) (P : Grassmannian n m) (ε : ℝ)
    (X : Finset (Euclidean n)) : Prop :=
  ∀ z ∈ differenceSet X, scaledBand n m P ε z

/-- The scaled projection multiplies every pairwise distance of `X` by a factor between
`1 - ε` and `1 + ε`. -/
def allScaledPairs (n m : ℕ) (P : Grassmannian n m) (ε : ℝ)
    (X : Finset (Euclidean n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X,
    (1 - ε) * ‖x - y‖ ≤ ‖scaledProjection n m P x - scaledProjection n m P y‖ ∧
      ‖scaledProjection n m P x - scaledProjection n m P y‖ ≤ (1 + ε) * ‖x - y‖

/-- Equivalence of the scaled and the unscaled two-sided bounds, for single vectors and for all
differences and pairs of points of a finite set. -/
def deterministicEquivalences : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → m ≤ n →
    ∀ (P : Grassmannian n m) (ε : ℝ), 0 < ε →
      (∀ z : Euclidean n, scaledBand n m P ε z ↔ projectionBand n m P ε z) ∧
      (∀ X : Finset (Euclidean n),
        (allScaledPairs n m P ε X ↔ allScaledDifferences n m P ε X) ∧
        (allScaledDifferences n m P ε X ↔ allProjectionDifferences n m P ε X))

/-- Probability bounds for a random projection with the canonical law: the size of the
difference set, the single-vector bound, the identity of events and the union bound, which need
no condition on `m`, and, when `m ≥ C ε⁻² log N`, the simplified bound with exponent constant
`c₀/2`. -/
def probabilisticConsequences : Prop :=

  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ 4 / c₀ ≤ C ∧
    ∀ (n m : ℕ) (_hn : 0 < n) (_hm : 0 < m) (hmn : m ≤ n)
      (N : ℕ) (_hN : 0 < N) (X : Finset (Euclidean n)), X.card = N →
      ∀ ε : ℝ, 0 < ε →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : Ω → Grassmannian n m),
        Measurable E → HasLaw (fun ω => (E ω).val) (canonicalProjectionLaw n m hmn) μ →
          (differenceSet X).card ≤ N ^ 2 ∧
          (∀ z : Euclidean n,
            1 - 2 * Real.exp (-(c₀ * ε ^ 2 * (m : ℝ))) ≤
              μ.real {ω | projectionBand n m (E ω) ε z}) ∧
          ({ω | allScaledPairs n m (E ω) ε X} : Set Ω) =
            {ω | allProjectionDifferences n m (E ω) ε X} ∧
          1 - (N : ℝ) ^ 2 * (2 * Real.exp (-(c₀ * ε ^ 2 * (m : ℝ)))) ≤
            1 - ((differenceSet X).card : ℝ) * (2 * Real.exp (-(c₀ * ε ^ 2 * (m : ℝ)))) ∧
          1 - ((differenceSet X).card : ℝ) * (2 * Real.exp (-(c₀ * ε ^ 2 * (m : ℝ)))) ≤
            μ.real {ω | allProjectionDifferences n m (E ω) ε X} ∧
          (((C / ε ^ 2) * Real.log (N : ℝ) ≤ (m : ℝ)) →
            (1 - 2 * Real.exp (-(c₀ * ε ^ 2 * (m : ℝ) / 2)) ≤
              μ.real {ω | allProjectionDifferences n m (E ω) ε X}) ∧
            (1 - 2 * Real.exp (-(c₀ * ε ^ 2 * (m : ℝ) / 2)) ≤
              μ.real {ω | allScaledPairs n m (E ω) ε X}))

/-- The deterministic equivalences together with the probability bounds. -/
def scaledProjectionEquivalenceStatement : Prop :=
  deterministicEquivalences ∧ probabilisticConsequences.{u}

end NumStability.HDP.Contract.ScaledProjectionEquivalence
