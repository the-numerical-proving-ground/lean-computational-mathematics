import ComputationalMathematics.Analysis.InnerProductSpace.RealProjectionMatrices
import ComputationalMathematics.Analysis.Probability.Haar.HomogeneousSpaceUniqueness
import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.HasLaw

/-!
# Concentration on the Grassmannian in projector coordinates

Everything is written in explicit matrix coordinates. A `k`-dimensional subspace of `ℝⁿ` is
a symmetric idempotent `n × n` matrix of trace `k`; the distance is the operator norm of the
difference, written as a supremum over unit vectors; and a random subspace `X` is invariant
if `P(X ∈ B) = P(Q X Qᵀ ∈ B)` for every orthogonal matrix `Q` and Borel set `B` of matrices.
There is one absolute constant `C > 0` such that for every `n ≥ 1`, every `k ≤ n` (all ranks),
every invariant random subspace `X` and every Lipschitz `f`, `f(X)` is integrable and
`f(X) - E f(X)` is sub-Gaussian with `‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip / √n`, where
`‖f‖_Lip` is the optimal nonnegative Lipschitz constant.
-/
noncomputable section
universe u
open MeasureTheory
open scoped BigOperators ENNReal
namespace NumStability.HDP.Contract.GrassmannianProjectorConcentration
/-- Real `n × n` matrices, as functions of two indices. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

/-- `A` is the orthogonal projection onto a `k`-dimensional subspace: it is symmetric,
idempotent and of trace `k`. -/
def Projector (n k : ℕ) (A : Mat n) : Prop :=
  (∀ i j, A i j = A j i) ∧
  (∀ i j, (∑ r, A i r * A r j) = A i j) ∧
  (∑ i, A i i) = (k : ℝ)

/-- The Grassmannian of `k`-dimensional subspaces of `ℝⁿ`, as projection matrices. -/
abbrev Grassmannian (n k : ℕ) := {A : Mat n // Projector n k A}

/-- The σ-algebra on the Grassmannian induced by the Borel σ-algebra of matrices. -/
instance rawMeasurableSpace (n k : ℕ) : MeasurableSpace (Grassmannian n k) :=
  (borel (Mat n)).comap (Subtype.val : Grassmannian n k → Mat n)

/-- `Q` is an orthogonal matrix: `QᵀQ = 1`. -/
def Orthogonal (n : ℕ) (Q : Mat n) : Prop :=
  ∀ i j, (∑ r, Q r i * Q r j) = if i = j then 1 else 0

/-- The conjugate `Q A Qᵀ`. -/
def Conjugate (n : ℕ) (Q A : Mat n) : Mat n :=
  fun i j => ∑ r, (∑ s, Q i s * A s r) * Q j r

/-- The operator norm of `A - B`: the supremum of `‖(A - B) x‖` over unit vectors `x`. -/
def Distance (n : ℕ) (A B : Mat n) : ℝ :=
  sSup {q : ℝ | ∃ x : Fin n → ℝ, (∑ j, x j ^ 2) = 1 ∧
    q = Real.sqrt (∑ i, (∑ j, (A i j - B i j) * x j) ^ 2)}

/-- The nonnegative Lipschitz constants of `f` for the operator-norm distance. -/
def Admissible {n k : ℕ} (f : Grassmannian n k → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ A B, |f A - f B| ≤ L * Distance n A.val B.val}

/-- Invariance in distribution of a random subspace under conjugation by every orthogonal
matrix, tested on Borel sets of matrices. -/
def Invariant {Ω : Type u} [MeasurableSpace Ω] (n k : ℕ)
    (μ : Measure Ω) (X : Ω → Grassmannian n k) : Prop :=
  ∀ Q : Mat n, Orthogonal n Q → ∀ B : Set (Mat n),
    @MeasurableSet (Mat n) (borel (Mat n)) B →
    μ {ω | (X ω).val ∈ B} = μ {ω | Conjugate n Q (X ω).val ∈ B}

/-- `ψ₂` concentration on the Grassmannian for all ranks and all invariant random subspaces,
with one absolute constant and the optimal Lipschitz constant; integrability and
sub-Gaussianity are conclusions. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → Grassmannian n k), Measurable X → Invariant n k μ X →
      ∀ f : Grassmannian n k → ℝ, (Admissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (X ω)
        let M := NumStability.LebesgueExpectation.expectation μ Y
        Integrable Y μ ∧
        NumStability.HDP.Scalar.SubGaussian.IsSubGaussian μ (fun ω => Y ω - M) ∧
        NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ (fun ω => Y ω - M) ≤
          ENNReal.ofReal (C * sInf (Admissible f) / Real.sqrt n)
end NumStability.HDP.Contract.GrassmannianProjectorConcentration
