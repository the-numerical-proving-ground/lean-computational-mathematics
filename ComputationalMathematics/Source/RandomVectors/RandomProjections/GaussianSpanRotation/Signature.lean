import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianSpanColumnGenerators.Signature

/-! # Law of the Gaussian column span, with rotations written in coordinates

For `m ≤ n` let `G` be a measurable `n × m` random matrix with independent standard normal
entries on any probability space. The span of the columns of `G` is measurable with law
`canonicalAmbientLaw n m hmn`, has dimension `m` almost surely, is zero when `m = 0` and is
almost surely all of `ℝⁿ` when `m = n`. For every orthogonal matrix `U`, a vector `y` lies in
the column span of `U G` exactly when `y = U x` for some `x` in the column span of `G`, the
product `U x` being computed in coordinates; the column span of `U G` is measurable and has the
same law as that of `G`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.GaussianSpanRotation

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

open scoped BigOperators
open GaussianSpanColumnGenerators (columnSpan)
open GaussianSpanMatrixRange (standardGaussianMatrixLaw canonicalAmbientLaw rotateMatrix)

/-- The vector `U x`, computed in coordinates. -/
def rotatedVector (n : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => ∑ j : Fin n, U.val i j * WithLp.ofLp x j)

/-- For every `n × m` standard Gaussian random matrix with `m ≤ n`: measurability, law and
almost-sure dimension of the column span, the cases `m = 0` and `m = n`, and, for each
orthogonal `U`, the coordinate description of the column span of `U G` and its law. -/
def Statement : Prop :=
  ∀ (n m : ℕ) (hmn : m ≤ n),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → RealMatrix n m),
      Measurable G → Measure.map G P = standardGaussianMatrixLaw n m →
      Measurable (fun ω => columnSpan n m (G ω)) ∧
      Measure.map (fun ω => columnSpan n m (G ω)) P = canonicalAmbientLaw n m hmn ∧
      (∀ᵐ ω ∂P, Module.finrank ℝ (columnSpan n m (G ω)) = m) ∧
      (m = 0 → ∀ ω, columnSpan n m (G ω) = ⊥) ∧
      (m = n → ∀ᵐ ω ∂P, columnSpan n m (G ω) = ⊤) ∧
      ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
        (∀ ω (y : EuclideanSpace ℝ (Fin n)),
          y ∈ columnSpan n m (rotateMatrix n m U (G ω)) ↔
            ∃ x ∈ columnSpan n m (G ω), rotatedVector n U x = y) ∧
        Measurable (fun ω => columnSpan n m (rotateMatrix n m U (G ω))) ∧
        Measure.map (fun ω => columnSpan n m (rotateMatrix n m U (G ω))) P =
          canonicalAmbientLaw n m hmn

end NumStability.HDP.Contract.GaussianSpanRotation
