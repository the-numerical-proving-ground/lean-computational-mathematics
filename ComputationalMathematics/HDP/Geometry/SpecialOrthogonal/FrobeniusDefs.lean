import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Frobenius geometry of real special orthogonal matrices

Use the actual determinant-one orthogonal matrix group. Flattening every matrix
entry into a finite Euclidean space gives its unnormalized Frobenius chord
metric. The Borel sigma-algebra below is built from that exact metric topology.
These stable definitions contain the data needed by later Haar results.
-/

noncomputable section
namespace NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

set_option linter.dupNamespace false in
/-- The special orthogonal group of real `n × n` matrices. -/
abbrev SpecialOrthogonal (n : ℕ) := ↥(Matrix.specialOrthogonalGroup (Fin n) ℝ)
/-- The Euclidean space of real coordinates indexed by matrix entries `(i, j)`. -/
abbrev MatrixCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

/-- The ambient Euclidean vector containing each matrix entry exactly once. -/
def entries (n : ℕ) (A : SpecialOrthogonal n) : MatrixCoordinates n :=
  WithLp.toLp 2 (fun ij : Fin n × Fin n => A.val ij.1 ij.2)

/-- Injectivity supplies the data required to induce a genuine metric. -/
theorem entries_injective (n : ℕ) : Function.Injective (entries n) := by
  intro A B h
  apply Subtype.ext
  funext i j
  have hcoord := congrArg (fun z : MatrixCoordinates n => WithLp.ofLp z (i, j)) h
  simpa only [entries, WithLp.ofLp_toLp] using hcoord

/-- Named metric data pulled back from the Euclidean space of all entries. -/
@[instance_reducible]
def frobeniusMetric (n : ℕ) : MetricSpace (SpecialOrthogonal n) :=
  MetricSpace.induced (entries n) (entries_injective n)
    (inferInstance : MetricSpace (MatrixCoordinates n))

/-- The Frobenius distance between two special orthogonal matrices. -/
def frobeniusDistance (n : ℕ) (A B : SpecialOrthogonal n) : ℝ :=
  @Dist.dist (SpecialOrthogonal n) (frobeniusMetric n).toPseudoMetricSpace.toDist A B

/-- The topology on the special orthogonal group induced by the Frobenius metric. -/
@[instance_reducible]
def frobeniusTopology (n : ℕ) : TopologicalSpace (SpecialOrthogonal n) :=
  (frobeniusMetric n).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
@[instance_reducible]
def frobeniusBorel (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) :=
  @borel (SpecialOrthogonal n) (frobeniusTopology n)

end NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
