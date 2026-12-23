/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TupleShears
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Util.TermReduce

/-! # Geometric Volume specification -/

set_option autoImplicit false
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications

/-- Real linear span of the given side vectors. -/
noncomputable def geometricTupleSpan {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  delta% tupleSpan x

/-- Side vectors regarded as elements of their own span. -/
noncomputable def geometricTupleInSpan {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    Fin k → geometricTupleSpan x :=
  delta% tupleInSubspace (geometricTupleSpan x) x
    (fun i => Submodule.subset_span (Set.mem_range_self i))

set_option backward.isDefEq.respectTransparency false in

/-- Intrinsic measure on the Euclidean subspace spanned by the side vectors. -/
noncomputable def geometricTupleMeasure {n k : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    @MeasureTheory.Measure (geometricTupleSpan x) (borel (geometricTupleSpan x)) :=
  delta% subspaceHaarMeasure (geometricTupleSpan x)

/-- Intrinsic volume in the extended nonnegative reals. -/
noncomputable def geometricVolumeENNReal {n k : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : ENNReal :=
  delta% parallelepipedMassAtDimension (geometricTupleInSpan x) (geometricTupleMeasure x)

/-- Real-valued volume of the parallelotope. -/
noncomputable def geometricVolume {n k : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (geometricVolumeENNReal x).toReal

/-- Square of the geometric volume expressed as a Gram determinant. -/
def gramDeterminantVolume : Prop :=
  ∀ (n k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin n)),
    Matrix.det (Matrix.gram ℝ x) = geometricVolume x ^ 2

/-- Add a linear combination of other sides to a chosen side. -/
noncomputable def singleSideShear {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n))
    (i : Fin k) (c : Fin k → ℝ) : Fin k → EuclideanSpace ℝ (Fin n) :=
  delta% sideShear x i c

/-- Apply a finite list of shears successively to the current side vectors. -/
noncomputable def applySideShears {n k : ℕ}
    (ops : List (Fin k × (Fin k → ℝ)))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    Fin k → EuclideanSpace ℝ (Fin n) :=
  delta% foldSideOperations singleSideShear ops x

/-- Shear invariance and orthogonal reduction properties for a given volume function. -/
def volumeShearClauses
    (volume : ∀ {n k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  (∀ (n k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin n))
    (i : Fin k) (c : Fin k → ℝ),
    Matrix.det (Matrix.gram ℝ (singleSideShear x i c)) =
      Matrix.det (Matrix.gram ℝ x) ∧
    volume (singleSideShear x i c) = volume x) ∧
  (∀ (n k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin n)),
    ∃ ops : List (Fin k × (Fin k → ℝ)),
      Pairwise (fun i j : Fin k =>
        inner ℝ ((applySideShears ops x) i) ((applySideShears ops x) j) = 0)) ∧
  (∀ (n k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin n)),
    Pairwise (fun i j : Fin k => inner ℝ (x i) (x j) = 0) →
    Matrix.det (Matrix.gram ℝ x) = volume x ^ 2)

/-- Invariance of intrinsic volume under successive side shears. -/
def volumeShear : Prop :=
  delta% volumeShearClauses (@geometricVolume)

end NumStability.OperatorTheory.Specifications
