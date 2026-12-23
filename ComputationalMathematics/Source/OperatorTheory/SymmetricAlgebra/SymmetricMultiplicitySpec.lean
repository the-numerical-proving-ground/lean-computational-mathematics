/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.NondecreasingIndicesSpec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Symmetric Multiplicity specification -/

set_option autoImplicit false
open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications

/-- Number of occurrences of an index in the given tuple. -/
def indexOccurrenceCount {n k : ℕ} (I : Fin k → Fin n) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => I i = j)).card

/-- Product of factorials of the occurrence counts of the entries of a tuple. -/
def tupleMultiplicityFactor {n k : ℕ} (I : Fin k → Fin n) : ℕ :=
  ∏ j : Fin n, Nat.factorial (indexOccurrenceCount I j)

/-- Multiplicity factor associated with a symmetric basis index. -/
def symmetricMultiplicity {n k : ℕ}
    (I : {I : Fin k → Fin n // I ∈ nondecreasingIndexSet n k}) : ℕ :=
  tupleMultiplicityFactor I.val

/-- Counting formula for the stabilizer of a tuple under permutations. -/
def symmetricMultiplicityDefinition : Prop :=
  ∀ (n k : ℕ), 0 < k →
    (∀ I : {I : Fin k → Fin n // I ∈ nondecreasingIndexSet n k},
      symmetricMultiplicity I =
        ∏ j ∈ Finset.univ.image I.val, Nat.factorial (indexOccurrenceCount I.val j)) ∧
    (∀ I : Fin k → Fin n,
      I ∈ increasingIndexSet n k → I ∈ nondecreasingIndexSet n k) ∧
    (∀ I : {I : Fin k → Fin n // I ∈ nondecreasingIndexSet n k},
      I.val ∈ increasingIndexSet n k → symmetricMultiplicity I = 1)

end NumStability.OperatorTheory.Specifications
