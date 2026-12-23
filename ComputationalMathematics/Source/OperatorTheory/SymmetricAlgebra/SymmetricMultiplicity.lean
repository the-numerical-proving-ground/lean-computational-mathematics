/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.SymmetricMultiplicitySpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Symmetric Multiplicity -/

set_option autoImplicit false
open scoped BigOperators
namespace NumStability.OperatorTheory

theorem symmetricMultiplicityDefinition : Specifications.symmetricMultiplicityDefinition := by
  intro n k _
  refine ⟨?_, ?_, ?_⟩
  · intro I
    dsimp [Specifications.symmetricMultiplicity, Specifications.tupleMultiplicityFactor]
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : ∀ i : Fin k, I.val i ≠ j := by
      intro i hi
      exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    simp [Specifications.indexOccurrenceCount, hz]
  · intro I hI
    exact (show StrictMono I from hI).monotone
  · intro I hI
    dsimp [Specifications.symmetricMultiplicity, Specifications.tupleMultiplicityFactor]
    apply Finset.prod_eq_one
    intro j _
    apply Nat.factorial_eq_one.mpr
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply (show StrictMono I.val from hI).injective
    exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm

end NumStability.OperatorTheory
