import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import Mathlib.Probability.HasLaw

/-!
# Random projection: root mean square and concentration of the norm

For `n > 0` and `m ≤ n`, let `E` be a random rank-`m` orthogonal projection of `ℝⁿ`, on any
probability space, whose matrix has the canonical law: the law of the conjugates of the
projection onto the first `m` coordinates by a normalized Haar-random orthogonal matrix. There
is an absolute constant `c > 0` such that for every fixed `z ∈ ℝⁿ`, `‖E z‖²` is integrable,
`√(E ‖E z‖²) = √(m/n)‖z‖`, and for every `ε > 0`, with probability at least `1 - 2 exp(-c ε² m)`,
`(1 - ε)√(m/n)‖z‖ ≤ ‖E z‖ ≤ (1 + ε)√(m/n)‖z‖`. The random projection need not be given as a
function of a Haar-random orthogonal matrix; only its law is prescribed.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.RandomProjectionNormConcentration
open MeasureTheory ProbabilityTheory
open NumStability.HDP.ProjectorMatrixGrassmannian

/-- The Borel σ-algebra on rank-`m` projection matrices, from the matrix entries. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  grassmannBorel n m

/-- The law of the conjugates of the projection onto the first `m` coordinates by a normalized
Haar-random orthogonal matrix, as a measure on `n × n` matrices. -/
def canonicalProjectionLaw (n m : ℕ) (hmn : m ≤ n) : Measure (RealMatrix n) :=
  NumStability.HDP.Matrix.Projection.haarProjectionLaw
    (NumStability.EuclideanProjection.firstCoordinates n m hmn)

/-- Root-mean-square identity and two-sided concentration of `‖E z‖` around `√(m/n)‖z‖`, for
every positive dimension, every rank `m ≤ n`, every fixed vector and every `ε > 0`. -/
def randomProjectionNormConcentrationStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n m : ℕ) (_hn : 0 < n) (hmn : m ≤ n)
      (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (E : Ω → Grassmannian n m),
      Measurable E →
      HasLaw (fun ω => (E ω).val) (canonicalProjectionLaw n m hmn) μ →
      ∀ z : Euclidean n,
        Integrable (fun ω => ‖projectedVector n (E ω).val z‖ ^ 2) μ ∧
        Real.sqrt (∫ ω, ‖projectedVector n (E ω).val z‖ ^ 2 ∂μ) =
          Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖ ∧
        ∀ ε : ℝ, 0 < ε →
          1 - 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) ≤ μ.real
            {ω | (1 - ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖ ≤
                    ‖projectedVector n (E ω).val z‖ ∧
                  ‖projectedVector n (E ω).val z‖ ≤
                    (1 + ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖}

end NumStability.HDP.Contract.RandomProjectionNormConcentration
