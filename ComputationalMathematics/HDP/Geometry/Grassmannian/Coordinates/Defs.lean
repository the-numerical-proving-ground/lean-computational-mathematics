import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.HasLaw

/-! Source-independent real coordinate Grassmannian data and event invariance. -/
noncomputable section
universe u
open MeasureTheory
open scoped BigOperators ENNReal
namespace NumStability.HDP.Geometry.Grassmannian.Coordinates
/-- Real `n × n` matrices, as functions of two indices. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

/-- `A` is a symmetric idempotent matrix with trace `k`, that is, an orthogonal projection of
rank `k`. -/
def Projector (n k : ℕ) (A : Mat n) : Prop :=
  (∀ i j, A i j = A j i) ∧
  (∀ i j, (∑ r, A i r * A r j) = A i j) ∧
  (∑ i, A i i) = (k : ℝ)

set_option linter.dupNamespace false in
/-- The Grassmannian of `k`-dimensional subspaces of `ℝⁿ`, as rank-`k` orthogonal projection
matrices. -/
abbrev Grassmannian (n k : ℕ) := {A : Mat n // Projector n k A}

instance rawMeasurableSpace (n k : ℕ) : MeasurableSpace (Grassmannian n k) :=
  (borel (Mat n)).comap (Subtype.val : Grassmannian n k → Mat n)

/-- `Q` is an orthogonal matrix: its columns are orthonormal. -/
def Orthogonal (n : ℕ) (Q : Mat n) : Prop :=
  ∀ i j, (∑ r, Q r i * Q r j) = if i = j then 1 else 0

/-- The conjugate `Q A Qᵀ` of `A` by `Q`. -/
def Conjugate (n : ℕ) (Q A : Mat n) : Mat n :=
  fun i j => ∑ r, (∑ s, Q i s * A s r) * Q j r

/-- The operator-norm distance between `A` and `B`: the supremum of `‖(A - B) x‖` over unit
vectors `x`. -/
def Distance (n : ℕ) (A B : Mat n) : ℝ :=
  sSup {q : ℝ | ∃ x : Fin n → ℝ, (∑ j, x j ^ 2) = 1 ∧
    q = Real.sqrt (∑ i, (∑ j, (A i j - B i j) * x j) ^ 2)}

/-- The set of nonnegative Lipschitz constants of `f` for the operator-norm distance. -/
def Admissible {n k : ℕ} (f : Grassmannian n k → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ A B, |f A - f B| ≤ L * Distance n A.val B.val}

/-- The law of the random projection `X` under `μ` is invariant under conjugation by every
orthogonal matrix. -/
def Invariant {Ω : Type u} [MeasurableSpace Ω] (n k : ℕ)
    (μ : Measure Ω) (X : Ω → Grassmannian n k) : Prop :=
  ∀ Q : Mat n, Orthogonal n Q → ∀ B : Set (Mat n),
    @MeasurableSet (Mat n) (borel (Mat n)) B →
    μ {ω | (X ω).val ∈ B} = μ {ω | Conjugate n Q (X ω).val ∈ B}

end NumStability.HDP.Geometry.Grassmannian.Coordinates
