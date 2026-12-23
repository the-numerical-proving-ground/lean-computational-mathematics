/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.ConjugateDualSpec

/-! # Conjugate Dual -/

set_option autoImplicit false
noncomputable section
universe u v

namespace NumStability.OperatorTheory

theorem literalConjugateDual : Specifications.conjugateDualRealization.{u, v} := by
  intro H K _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    constructor
    · rintro ⟨phi, hphi⟩
      have heq : g = fun x => phi x := funext fun x => (hphi x).symm
      subst g
      intro a b x y
      simp only [map_add, map_smulₛₗ, starRingEnd_apply, smul_eq_mul]
    · intro hg
      refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
      · intro x y
        simpa only [one_smul, star_one, one_mul] using hg 1 1 x y
      · intro a x
        simpa only [zero_smul, add_zero, star_zero, zero_mul,
          starRingEnd_apply, smul_eq_mul] using hg a 0 x 0
  · intro phi psi a x
    exact ⟨rfl, rfl⟩
  · simp [Specifications.tensorRelations, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.add_tmul, TensorProduct.tmul_add]
  · simp [Specifications.tensorRelations, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.add_tmul, TensorProduct.tmul_add]

end NumStability.OperatorTheory
