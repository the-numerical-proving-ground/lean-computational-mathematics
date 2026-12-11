import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Finite real subspaces and projection topology

Fixed-dimensional Euclidean subspaces carry the topology induced by their
ambient orthogonal projections in operator norm, and its Borel structure.
Uniform random subspaces are measurable realizations whose laws are invariant
under every orthogonal change of coordinates.
-/

noncomputable section
namespace NumStability.HDP.RealSubspace
open MeasureTheory

/-- Real Euclidean space of dimension `n`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Real linear subspaces of `Euclidean n`. -/
abbrev Subspace (n : ℕ) := Submodule ℝ (Euclidean n)

/-- The actual ambient orthogonal projection. Finite dimension supplies its
existence; no projection or tail estimate is an input hypothesis. -/
def projectionOperator (n : ℕ) (E : Subspace n) : Euclidean n →L[ℝ] Euclidean n :=
  E.starProjection

/-- Projection distance d(E,F)=||P_E-P_F||, in the Euclidean operator norm. -/
def projectionDistance (n : ℕ) (E F : Subspace n) : ℝ :=
  ‖projectionOperator n E-projectionOperator n F‖

/-- Topology pulled back from actual projection operators with their operator
norm. Its relative topology on fixed-rank subspaces is exactly the topology
specified by the projection distance. -/
@[instance_reducible] def subspaceTopology (n : ℕ) : TopologicalSpace (Subspace n) :=
  TopologicalSpace.induced (projectionOperator n) inferInstance

/-- Explicit Borel σ-algebra of the projection-metric topology. -/
@[instance_reducible] def subspaceBorel (n : ℕ) : MeasurableSpace (Subspace n) :=
  @borel (Subspace n) (subspaceTopology n)

/-- The topology on subspaces induced by their orthogonal projections. -/
local instance (n : ℕ) : TopologicalSpace (Subspace n) := subspaceTopology n
/-- The Borel σ-algebra on subspaces for the projection topology. -/
local instance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n

/-- Actual m-dimensional linear subspaces, not a supplied projection matrix or
an almost-everywhere rank premise. -/
abbrev Grassmannian (n m : ℕ) := {E : Subspace n // Module.finrank ℝ E=m}

/-- Relative Borel σ-algebra on fixed-dimensional subspaces. Borel of an induced
(subtype) topology equals this comap (`MeasureTheory.borel_comap`). -/
@[instance_reducible] def grassmannBorel (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  (subspaceBorel n).comap (Subtype.val : Grassmannian n m → Subspace n)

/-- The relative Borel σ-algebra on `m`-dimensional subspaces. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- Forward orthogonal image U(E). Dimension preservation and measurability are ordinary derived facts,
not concentration premises in the source proposition. -/
def rotateSubspace (n : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (E : Subspace n) : Subspace n :=
  E.map (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ))

/-- Orthogonal invariance of a random fixed-dimensional subspace. Testing ambient
Borel subspace sets is equivalent to testing all relative Borel subsets of
G(n,m), since E is Grassmann-valued and grassmannBorel is the relative comap.
This specifies the law through measurable events. -/
def UniformRandomSubspace {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (P : Measure Ω) (E : Ω → Grassmannian n m) : Prop :=
  Measurable E ∧
    ∀ (U : Matrix.orthogonalGroup (Fin n) ℝ) (A : Set (Subspace n)),
      @MeasurableSet (Subspace n) (subspaceBorel n) A →
      P {ω | (E ω).val∈A}=P {ω | rotateSubspace n U (E ω).val∈A}

/-- Literal Q=sqrt(n/m) P_E, acting into the ambient real Euclidean space. Applications with ordinary real scaling require m>0. -/
def scaledProjection (n m : ℕ) (E : Grassmannian n m) : Euclidean n →L[ℝ] Euclidean n :=
  Real.sqrt ((n:ℝ)/(m:ℝ)) • projectionOperator n E.val

end NumStability.HDP.RealSubspace

end
