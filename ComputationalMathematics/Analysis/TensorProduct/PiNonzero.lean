/-
SPDX-License-Identifier: MIT
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Nonzero elementary tensors in a finite indexed product

For each nonzero factor vector, choose a linear functional taking value one.
The product of these functionals descends to the indexed tensor quotient and
takes value one on the prescribed elementary tensor. This proves nonvanishing
over any field, including the empty indexed family.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NumStability

/-- An elementary tensor with every factor nonzero is nonzero. -/
theorem piTensorProduct_tprod_ne_zero {ι K : Type*} [Fintype ι] [Field K]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (u : ∀ i, M i) (hu : ∀ i, u i ≠ 0) : PiTensorProduct.tprod K u ≠ 0 := by
  classical
  choose f hf using fun i => Module.Projective.exists_dual_eq_one K (hu i)
  let g : MultilinearMap (RingHom.id K) M K := (MultilinearMap.mkPiAlgebra K ι K).compLinearMap f
  have hg : g u = 1 := by
    simp [g, MultilinearMap.compLinearMap_apply, hf]
  have hvalue : PiTensorProduct.lift g (PiTensorProduct.tprod K u) = 1 := by
    rw [PiTensorProduct.lift.tprod, hg]
  intro hzero
  rw [hzero, map_zero] at hvalue
  exact zero_ne_one hvalue

end NumStability
