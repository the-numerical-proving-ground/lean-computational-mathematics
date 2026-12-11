import ComputationalMathematics.HDP.Geometry.Grassmannian.HaarLaw
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw

/-!
# Law of the range of a Gaussian matrix

Let `G` be a measurable real `n × m` random matrix, `m ≤ n`, on any probability space, whose
entries are independent standard normal variables. Its range `imageSubspace n m G` is a random
linear subspace of `ℝⁿ`, where subspaces carry the Borel structure given by the operator norm
of their orthogonal projections; singular matrices are included.

The range is measurable and its law is `canonicalAmbientLaw n m hmn`, the image of the span of
the first `m` coordinate vectors under a normalized Haar-random orthogonal matrix. The range has
dimension `m` almost surely, it is `⊥` when `m = 0` and almost surely `⊤` when `m = n`. For every
orthogonal matrix `U`, the range of `U G` is the image of the range of `G` under `U` at every
outcome, it is measurable, and both the range of `U G` and the image under `U` of the range of
`G` have the law `canonicalAmbientLaw n m hmn`. The measure `canonicalAmbientLaw n m hmn` is
given here explicitly as an image of the Haar measure; it does not depend on `G`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.GaussianSpanMatrixRange

/-- Real `n × m` matrices. -/
abbrev RealMatrix (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ
/-- Linear subspaces of `ℝⁿ`. -/
abbrev Subspace (n : ℕ) := NumStability.HDP.RealSubspace.Subspace n

/-- The product of the Borel σ-algebras of the entries. -/
local instance matrixMeasurableSpace (n m : ℕ) : MeasurableSpace (RealMatrix n m) :=
  MeasurableSpace.pi

/-- The Borel σ-algebra on subspaces of `ℝⁿ` given by the operator norm of their orthogonal
projections. -/
local instance ambientBorel (n : ℕ) : MeasurableSpace (Subspace n) :=
  NumStability.HDP.RealSubspace.subspaceBorel n

/-- The law of an `n × m` matrix with independent standard normal entries. -/
def standardGaussianMatrixLaw (n m : ℕ) : Measure (RealMatrix n m) :=
  Measure.pi (fun _ : Fin n =>
    Measure.pi (fun _ : Fin m => gaussianReal 0 1))

/-- The range of a matrix, as a subspace of `ℝⁿ`. -/
def imageSubspace (n m : ℕ) (A : RealMatrix n m) : Subspace n :=
  LinearMap.range (Matrix.toEuclideanLin A)

/-- The law of the image of the span of the first `m` coordinate vectors under a normalized
Haar-random orthogonal matrix. -/
def canonicalAmbientLaw (n m : ℕ) (hmn : m ≤ n) : Measure (Subspace n) :=
  NumStability.HDP.RealSubspace.canonicalHaarSubspaceLaw
    (NumStability.EuclideanProjection.firstCoordinates n m hmn)

/-- Left multiplication of an `n × m` matrix by an orthogonal matrix. -/
def rotateMatrix (n m : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : RealMatrix n m) : RealMatrix n m :=
  (U : Matrix (Fin n) (Fin n) ℝ) * A

/-- For every `n × m` standard Gaussian random matrix with `m ≤ n`: measurability and law of
its range, almost-sure dimension `m`, the cases `m = 0` and `m = n`, and orthogonal
equivariance of the range together with invariance of its law. -/
def Statement : Prop :=
  ∀ (n m : ℕ) (hmn : m ≤ n),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → RealMatrix n m),
      Measurable G → HasLaw G (standardGaussianMatrixLaw n m) P →
      Measurable (fun ω => imageSubspace n m (G ω)) ∧
      HasLaw (fun ω => imageSubspace n m (G ω)) (canonicalAmbientLaw n m hmn) P ∧
      (∀ᵐ ω ∂P, Module.finrank ℝ (imageSubspace n m (G ω)) = m) ∧
      (m = 0 → ∀ ω, imageSubspace n m (G ω) = ⊥) ∧
      (m = n → ∀ᵐ ω ∂P, imageSubspace n m (G ω) = ⊤) ∧
      ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
        (∀ ω, imageSubspace n m (rotateMatrix n m U (G ω)) =
          NumStability.HDP.RealSubspace.rotateSubspace n U (imageSubspace n m (G ω))) ∧
        Measurable (fun ω => imageSubspace n m (rotateMatrix n m U (G ω))) ∧
        HasLaw (fun ω => imageSubspace n m (rotateMatrix n m U (G ω)))
          (canonicalAmbientLaw n m hmn) P ∧
        HasLaw (fun ω => NumStability.HDP.RealSubspace.rotateSubspace n U
          (imageSubspace n m (G ω))) (canonicalAmbientLaw n m hmn) P

end NumStability.HDP.Contract.GaussianSpanMatrixRange
