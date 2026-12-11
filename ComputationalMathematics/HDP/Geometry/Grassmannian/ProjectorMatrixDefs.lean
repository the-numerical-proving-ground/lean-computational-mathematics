import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Fixed-dimensional orthogonal projectors in real coordinates

Symmetric idempotent matrices of trace m represent the m-dimensional Euclidean
subspaces. Their coordinate Borel structure and full orthogonal-conjugation law
are defined directly; actual projections use finite matrix-vector products.
-/
noncomputable section
namespace NumStability.HDP.ProjectorMatrixGrassmannian
open MeasureTheory
open scoped BigOperators

/-- The Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Real `n × n` matrices. -/
abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Symmetric idempotents are exactly real orthogonal projection matrices;
on this locus trace equals dimension of the range. -/
def IsProjector (n m : ℕ) (P : RealMatrix n) : Prop :=
  P.transpose = P ∧ P * P = P ∧ Matrix.trace P = (m : ℝ)

/-- Actual orthogonal projectors of exact range dimension m. No projector,
rank conclusion or tail bound is supplied outside this algebraic object type. -/
abbrev Grassmannian (n m : ℕ) := {P : RealMatrix n // IsProjector n m P}

/-- Literal square-matrix orthogonality. Over finite real matrices this also
implies Q Q-transpose = I and hence is exactly the full orthogonal group. -/
def IsOrthogonal (n : ℕ) (Q : RealMatrix n) : Prop := Q.transpose * Q = 1

/-- The conjugate `Q P Qᵀ` of `P` by `Q`. -/
def conjugate (n : ℕ) (Q P : RealMatrix n) : RealMatrix n := Q * P * Q.transpose

/-- Borel sigma-algebra of the usual finite coordinate matrix topology. Its
restriction below agrees with the Borel structure of the projection operator norm. -/
@[instance_reducible] def matrixBorel (n : ℕ) : MeasurableSpace (RealMatrix n) := borel (RealMatrix n)

/-- The σ-algebra on rank-`m` projection matrices induced from the Borel σ-algebra of real
matrices. -/
@[instance_reducible] def grassmannBorel (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  (matrixBorel n).comap (Subtype.val : Grassmannian n m → RealMatrix n)

/-- The Grassmannian of rank-`m` projection matrices carries the σ-algebra `grassmannBorel`. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- Full invariant law of the actual projection observation, tested on all
coordinate-matrix Borel sets. Relative Borel tests are exactly their preimages;
orthogonal conjugation preserves the symmetric/idempotent/trace-m locus. -/
def UniformRandomProjector {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (μ : Measure Ω) (E : Ω → Grassmannian n m) : Prop :=
  Measurable E ∧
    ∀ (Q : RealMatrix n), IsOrthogonal n Q →
    ∀ (A : Set (RealMatrix n)), @MeasurableSet (RealMatrix n) (matrixBorel n) A →
      μ {ω | (E ω).val ∈ A} = μ {ω | conjugate n Q (E ω).val ∈ A}

/-- Actual matrix-vector multiplication, exposed as a finite coordinate sum. -/
def projectedVector (n : ℕ) (P : RealMatrix n) (x : Euclidean n) : Euclidean n :=
  WithLp.toLp 2 (fun i => ∑ j : Fin n, P i j * (WithLp.ofLp x) j)

/-- Literal sqrt(n/m) times the projected vector, with scaling also exposed
coordinatewise. The theorem target requires m>0. -/
def scaledProjection (n m : ℕ) (P : Grassmannian n m) (x : Euclidean n) : Euclidean n :=
  WithLp.toLp 2 (fun i => Real.sqrt ((n : ℝ) / (m : ℝ)) *
    (WithLp.ofLp (projectedVector n P.val x)) i)

end NumStability.HDP.ProjectorMatrixGrassmannian
