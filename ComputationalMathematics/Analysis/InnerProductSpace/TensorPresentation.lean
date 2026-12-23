/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorFunctionals
import ComputationalMathematics.Analysis.Multilinear.ConjugationEquivalence
import ComputationalMathematics.Analysis.TensorProduct.Presentation

/-!
# Functional identifications of the free-module tensor presentation

The fixed four-relation quotient is linearly equivalent to all separately
conjugate-linear functionals and star-semilinearly equivalent to all bilinear
functionals. These compose the proved canonical quotient equivalence with the
finite-dimensional tensor-functional representation and whole-value conjugation.
The evaluation rules retain finite formal sums and conjugate every coefficient
when passing to bilinear functionals. Neither factor needs positive dimension.
-/

set_option autoImplicit false
noncomputable section

namespace NumStability.TensorPresentation

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The literal quotient, identified linearly with all conjugate-bilinear functionals. -/
def conjugateFunctionalEquiv :
    Space ℂ H K ≃ₗ[ℂ] H →ₛₗ[starRingEnd ℂ] K →ₛₗ[starRingEnd ℂ] ℂ :=
  (canonicalEquiv ℂ H K).trans tensorConjugateBilinearEquiv

/-- Whole-value conjugation gives an identification with all bilinear functionals. -/
def bilinearFunctionalEquiv :
    Space ℂ H K ≃ₛₗ[starRingEnd ℂ] H →ₗ[ℂ] K →ₗ[ℂ] ℂ :=
  conjugateFunctionalEquiv.trans MultilinearForms.conjugateBilinearEquiv

/-- Evaluation of an arbitrary formal finite-sum representative. -/
theorem conjugateFunctionalEquiv_project (E : Free ℂ H K) (u : H) (v : K) :
    conjugateFunctionalEquiv.toLinearMap (project ℂ H K E) u v =
      E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2)) := by
  change tensorConjugateBilinearMap (freeLift (TensorProduct.mk ℂ H K) E) u v = _
  simp [freeLift, Finsupp.linearCombination_apply, Finsupp.sum]

/-- Evaluation in bilinear functionals conjugates coefficients and reverses inner slots. -/
theorem bilinearFunctionalEquiv_project (E : Free ℂ H K) (u : H) (v : K) :
    bilinearFunctionalEquiv.toLinearMap (project ℂ H K E) u v =
      E.sum (fun p c => star c * (inner ℂ p.1 u * inner ℂ p.2 v)) := by
  change star (conjugateFunctionalEquiv.toLinearMap (project ℂ H K E) u v) = _
  rw [conjugateFunctionalEquiv_project]
  simp [Finsupp.sum]

/-- The two identifications differ by whole-value conjugation at every quotient class. -/
theorem bilinearFunctionalEquiv_apply (t : Space ℂ H K) (u : H) (v : K) :
    bilinearFunctionalEquiv.toLinearMap t u v =
      star (conjugateFunctionalEquiv.toLinearMap t u v) := rfl

end NumStability.TensorPresentation
