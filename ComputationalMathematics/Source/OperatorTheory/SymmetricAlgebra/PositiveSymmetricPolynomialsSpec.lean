/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.SymmetricPolynomialsSpec

/-! # Positive Symmetric Polynomials specification -/

set_option autoImplicit false
universe u
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace NumStability.OperatorTheory.Specifications

/-- Elementary and complete symmetric functions written as sums over ordered tuples. -/
def positiveSymmetricPolynomialsDefinition : Prop :=
  ∀ (R : Type u) [AddCommMonoid R] [Semigroup R] (n : ℕ) (_hn : 0 < n)
    (α : Fin n → R)
    (hcomm : Pairwise (fun i j : Fin n => Commute (α i) (α j)))
    (k : ℕ) (hk : 0 < k),
    elementarySymmetricValue α hcomm k hk =
      ∑ I : {I : Fin k → Fin n // I ∈ increasingIndexSet n k},
        ((List.finRange k).drop 1).foldl
          (fun acc j => acc * α (I.val j)) (α (I.val ⟨0,hk⟩)) ∧
    completeSymmetricValue α hcomm k hk =
      ∑ I : {I : Fin k → Fin n // I ∈ nondecreasingIndexSet n k},
        ((List.finRange k).drop 1).foldl
          (fun acc j => acc * α (I.val j)) (α (I.val ⟨0,hk⟩))

end NumStability.OperatorTheory.Specifications
