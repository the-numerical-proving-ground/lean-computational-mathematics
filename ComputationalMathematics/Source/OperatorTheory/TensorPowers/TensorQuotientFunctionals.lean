/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorFunctionals
import ComputationalMathematics.Analysis.Multilinear.Conjugation
import ComputationalMathematics.Analysis.TensorProduct.Presentation
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorQuotientSpec

/-! # Tensor Quotient Functionals -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
universe u v

namespace NumStability.OperatorTheory

theorem tensorQuotientFunctionalDescent : Specifications.tensorQuotientFunctionalDescent.{u, v} := by
  intro H K _ _ _ _ _ _ F symbol generators R Q project
  let L : Q →ₗ[ℂ] H ⊗[ℂ] K := TensorPresentation.lift (TensorProduct.mk ℂ H K)
  let Phi : Q →ₗ[ℂ] H →ₛₗ[starRingEnd ℂ] K →ₛₗ[starRingEnd ℂ] ℂ :=
    tensorConjugateBilinearMap.comp L
  let Psi : Q →ₛₗ[starRingEnd ℂ] H →ₗ[ℂ] K →ₗ[ℂ] ℂ :=
    MultilinearForms.conjugateBilinear.comp Phi
  have hPhi (E : F) (u : H) (v : K) :
      Phi (project E) u v = E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2)) := by
    change tensorConjugateBilinearMap
      (TensorPresentation.freeLift (TensorProduct.mk ℂ H K) E) u v = _
    simp [TensorPresentation.freeLift, Finsupp.linearCombination_apply, Finsupp.sum]
  constructor
  · intro E E' h u v
    rw [← hPhi, ← hPhi, h]
  · refine ⟨Phi, Psi, hPhi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c x y u v
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hPhi]
      simp [symbol]
    · intro E u v
      change star (Phi (project E) u v) = _
      rw [hPhi]
      simp [Finsupp.sum]
    · intro t u v
      rfl
    · intro a b t u₁ u₂ v
      simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
        starRingEnd_apply, smul_eq_mul]
    · intro a b t u v₁ v₂
      simp only [map_add, map_smulₛₗ, starRingEnd_apply, smul_eq_mul]
    · intro a b t u₁ u₂ v
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    · intro a b t u v₁ v₂
      simp only [map_add, map_smul, smul_eq_mul]
    · intro c t u v
      simp only [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul]

end NumStability.OperatorTheory
