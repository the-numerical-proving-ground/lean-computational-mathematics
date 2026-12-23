/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct
import ComputationalMathematics.Analysis.TensorProduct.PiInvertibility
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Invertibility of positive tensor powers

A positive tensor power of an endomorphism of a finite-dimensional complex
inner product space is bijective exactly when the endomorphism is bijective.
The proof uses factorwise invertibility on the indexed tensor product.
For a zero-dimensional factor, both endomorphisms are bijective because
their spaces are subsingletons.
-/

set_option autoImplicit false

namespace NumStability

/-- A positive tensor power is bijective exactly when its factor is bijective,
including when the underlying vector space has dimension zero. -/
theorem tensorPower_bijective_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) (A : H →ₗ[ℂ] H) :
    Function.Bijective (PiTensorProduct.map (fun _ : Fin k => A) :
      PiTensorProduct ℂ (fun _ : Fin k => H) →ₗ[ℂ]
        PiTensorProduct ℂ (fun _ : Fin k => H)) ↔ Function.Bijective A := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · let := hH
    constructor
    · intro _
      exact Function.bijective_of_subsingleton A
    · intro _
      exact (Module.End.isUnit_iff _).mp
        (piTensorProduct_map_isUnit_of_subsingleton_factor
          (M := fun _ : Fin k => H) ⟨0, hk⟩ (fun _ => A))
  · let := hH
    refine (Module.End.isUnit_iff _).symm.trans ((piTensorProduct_map_isUnit_iff
      (M := fun _ : Fin k => H) (fun _ => inferInstance) (fun _ => A)).trans ⟨?_, ?_⟩)
    · intro h
      exact (Module.End.isUnit_iff A).mp (h ⟨0, hk⟩)
    · exact fun h _ => (Module.End.isUnit_iff A).mpr h

end NumStability
