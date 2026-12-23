/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.AdditiveOperatorSpec
import ComputationalMathematics.Analysis.TensorProduct.AdditiveMap

/-! # Additive Operator -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

theorem additiveOperatorDefinition : Specifications.additiveOperatorDefinition := by
  intro H _ _ _ k hk A
  refine ⟨rfl,?_,?_⟩
  · intro j x
    change PiTensorProduct.singleSlotMap A j (PiTensorProduct.tprod ℂ x) = _
    rw [PiTensorProduct.singleSlotMap_tprod]
    congr 1
    funext i
    by_cases hi : i = j <;> simp [hi]
  · intro x
    change PiTensorProduct.additiveMap A (PiTensorProduct.tprod ℂ x) = _
    rw [PiTensorProduct.additiveMap_tprod]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext i
    by_cases hi : i = j <;> simp [hi]

end NumStability.OperatorTheory
