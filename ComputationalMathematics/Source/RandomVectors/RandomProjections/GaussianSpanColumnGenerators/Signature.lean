import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianSpanMatrixRange.Signature

/-! # Law of the span of the columns of a Gaussian matrix

For `m ≤ n` let `G` be a measurable `n × m` random matrix with independent standard normal
entries on any probability space, its law being stated as an image measure. The span of the
columns of `G` is a measurable random subspace of `ℝⁿ`, whose law is
`canonicalAmbientLaw n m hmn`, the law of the image of the first `m` coordinate directions under
a normalized Haar-random orthogonal matrix. The span has dimension `m` almost surely, is zero
when `m = 0`, and is almost surely all of `ℝⁿ` when `m = n`. For every orthogonal matrix `U`,
the span of the columns of `U G` is the image under `U` of the span of the columns of `G`, it is
measurable, and both random subspaces have the same law.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.GaussianSpanColumnGenerators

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

/-- The span of the columns of a matrix. -/
def columnSpan (n m : ℕ) (A : RealMatrix n m) : Subspace n :=
  Submodule.span ℝ (Set.range (fun j : Fin m => (WithLp.toLp 2 fun i : Fin n => A i j)))

open GaussianSpanMatrixRange (standardGaussianMatrixLaw canonicalAmbientLaw rotateMatrix)

/-- For every `n × m` standard Gaussian random matrix with `m ≤ n`: measurability and law of the
column span, its almost-sure dimension `m`, the cases `m = 0` and `m = n`, and equivariance and
invariance of its law under orthogonal transformations. -/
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
        (∀ ω, columnSpan n m (rotateMatrix n m U (G ω)) =
          NumStability.HDP.RealSubspace.rotateSubspace n U (columnSpan n m (G ω))) ∧
        Measurable (fun ω => columnSpan n m (rotateMatrix n m U (G ω))) ∧
        Measure.map (fun ω => columnSpan n m (rotateMatrix n m U (G ω))) P =
          canonicalAmbientLaw n m hmn ∧
        Measure.map (fun ω => NumStability.HDP.RealSubspace.rotateSubspace n U
          (columnSpan n m (G ω))) P = canonicalAmbientLaw n m hmn

end NumStability.HDP.Contract.GaussianSpanColumnGenerators
