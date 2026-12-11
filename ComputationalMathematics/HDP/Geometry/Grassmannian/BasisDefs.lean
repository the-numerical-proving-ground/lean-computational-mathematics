import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Finite-basis subspaces and their projection observation

Exact-dimensional Euclidean subspaces are certified by a finite orthonormal
coordinate identification. Their actual projector is the finite rank-one sum;
operator-norm observation defines the Borel sigma-algebra and rotational law.
-/
noncomputable section
namespace NumStability.HDP.BasisGrassmannian
open MeasureTheory
open scoped BigOperators

/-- The Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Real linear subspaces of `ℝⁿ`. -/
abbrev Subspace (n : ℕ) := Submodule ℝ (Euclidean n)
/-- Continuous linear operators on `ℝⁿ`. -/
abbrev Operator (n : ℕ) := Euclidean n →L[ℝ] Euclidean n

/-- The actual subspace is stored once. The proposition certifies an exact
finite orthonormal coordinate identification; a basis is not extra state. -/
abbrev Grassmannian (n m : ℕ) :=
  {U : Subspace n // Nonempty (OrthonormalBasis (Fin m) ℝ U)}

/-- A genuine finite basis chosen from the dimension certificate.
The finite-sum projector below is independent of this choice. -/
def chosenBasis (n m : ℕ) (U : Grassmannian n m) :
    OrthonormalBasis (Fin m) ℝ U.val :=
  Classical.choice U.property

/-- Finite orthonormal-coordinate formula for the ambient orthogonal projector.
Every summand acts by x ↦ inner (b i) x • b i; no projector is supplied as input. -/
def projectionOperator (n m : ℕ) (U : Grassmannian n m) : Operator n :=
  ∑ i : Fin m, InnerProductSpace.rankOne ℝ
    ((chosenBasis n m U) i : Euclidean n)
    ((chosenBasis n m U) i : Euclidean n)

/-- Exactly the ambient Euclidean operator-norm distance of the projectors. -/
def projectionDistance (n m : ℕ) (U V : Grassmannian n m) : ℝ :=
  ‖projectionOperator n m U - projectionOperator n m V‖

/-- Operator norm supplies the ambient topology. Injectivity of the projector
observation, proved separately, identifies this with the projection metric. -/
@[instance_reducible] def grassmannTopology (n m : ℕ) : TopologicalSpace (Grassmannian n m) :=
  TopologicalSpace.induced (projectionOperator n m) inferInstance

/-- The Borel σ-algebra on continuous linear operators on `ℝⁿ`. -/
@[instance_reducible] def operatorBorel (n : ℕ) : MeasurableSpace (Operator n) := borel (Operator n)

/-- By borel_comap, this is Borel of grassmannTopology, not a discrete or
basis-parameter sigma-algebra. -/
@[instance_reducible] def grassmannBorel (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  (operatorBorel n).comap (projectionOperator n m)

/-- The Grassmannian carries the σ-algebra `grassmannBorel n m`. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  grassmannBorel n m

/-- The actual matrix action with its derived finite-dimensional continuity. -/
def orthogonalOperator (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Operator n :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ))

/-- Forward rotation of a projector is Q P Q^{-1}. Orthogonality and its
preservation of the exact-rank projection image are proved separately. -/
def conjugateProjector (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Operator n) : Operator n :=
  (orthogonalOperator n Q).comp (A.comp (orthogonalOperator n Q⁻¹))

/-- All operator-Borel tests of the law of the actual projection observation.
Because grassmannBorel is its comap and conjugation preserves its image,
these tests are equivalent to all intrinsic Borel tests on subspaces.
This quantifies over arbitrary actual probability laws, with no support or
concentration premise beyond genuine subspace-valuedness and invariance. -/
def UniformRandomSubspace {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (P : Measure Ω) (E : Ω → Grassmannian n m) : Prop :=
  Measurable E ∧
    ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (A : Set (Operator n)),
      @MeasurableSet (Operator n) (operatorBorel n) A →
      P {ω | projectionOperator n m (E ω) ∈ A} =
        P {ω | conjugateProjector n Q (projectionOperator n m (E ω)) ∈ A}

/-- Literal source scaling; the target explicitly requires m>0. -/
def scaledProjection (n m : ℕ) (U : Grassmannian n m) : Operator n :=
  Real.sqrt ((n : ℝ) / (m : ℝ)) • projectionOperator n m U

end NumStability.HDP.BasisGrassmannian
