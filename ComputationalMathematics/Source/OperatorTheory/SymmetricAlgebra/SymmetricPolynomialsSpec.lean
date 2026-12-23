/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.NondecreasingIndicesSpec
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Logic.Pairwise

/-! # Symmetric Polynomials specification -/

set_option autoImplicit false
universe u
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace NumStability.OperatorTheory.Specifications

/-- Product of the values at the indices in a tuple of positive length. -/
def positiveTupleMonomial {R : Type u} [Semigroup R] {n k : ℕ}
    (hk : 0 < k) (α : Fin n → R) (I : Fin k → Fin n) : R :=
  ((List.finRange k).drop 1).foldl
    (fun acc j => acc * α (I j)) (α (I ⟨0, hk⟩))

/-- Elementary symmetric polynomial evaluated on a finite list. -/
def elementarySymmetricValue {R : Type u} [AddCommMonoid R] [Semigroup R]
    {n : ℕ} (α : Fin n → R)
    (_hcomm : Pairwise (fun i j : Fin n => Commute (α i) (α j)))
    (k : ℕ) (hk : 0 < k) : R :=
  ∑ I : {I : Fin k → Fin n // I ∈ increasingIndexSet n k},
    positiveTupleMonomial hk α I.val

/-- Complete homogeneous symmetric polynomial evaluated on a finite list. -/
def completeSymmetricValue {R : Type u} [AddCommMonoid R] [Semigroup R]
    {n : ℕ} (α : Fin n → R)
    (_hcomm : Pairwise (fun i j : Fin n => Commute (α i) (α j)))
    (k : ℕ) (hk : 0 < k) : R :=
  ∑ I : {I : Fin k → Fin n // I ∈ nondecreasingIndexSet n k},
    positiveTupleMonomial hk α I.val

end NumStability.OperatorTheory.Specifications
