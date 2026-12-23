/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.Presentation

/-!
# Linear maps on the free-module tensor presentation

Two linear factor maps induce a total linear map on the fixed four-relation
quotients. This uses the already proved quotient lift of the bilinear class
map. The elementary rule determines the map uniquely, the full finite-sum
formula preserves coefficients, and equal representatives give equal images.
No inner product, dimension, or chosen functional realization is needed.
-/

set_option autoImplicit false
noncomputable section

namespace NumStability.TensorPresentation

variable {R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- The actual quotient lift of the factor maps followed by the bilinear class map. -/
def map (A : M →ₗ[R] M') (B : N →ₗ[R] N') : Space R M N →ₗ[R] Space R M' N' :=
  lift ((bilinear R M' N').compl₁₂ A B)

@[simp]
theorem map_symbol (A : M →ₗ[R] M') (B : N →ₗ[R] N') (x : M) (y : N) :
    map A B (project R M N (symbol R M N x y)) =
      project R M' N' (symbol R M' N' (A x) (B y)) := by
  simp [map]

/-- The finite-sum extension on every representative retains each coefficient. -/
theorem map_project (A : M →ₗ[R] M') (B : N →ₗ[R] N') (E : Free R M N) :
    map A B (project R M N E) =
      E.sum (fun p c => c • project R M' N' (symbol R M' N' (A p.1) (B p.2))) := by
  simp only [map, lift_project, freeLift, Finsupp.linearCombination_apply,
    LinearMap.compl₁₂_apply, bilinear_apply]

/-- Equivalent formal expressions have the same finite-sum image. -/
theorem map_representatives (A : M →ₗ[R] M') (B : N →ₗ[R] N')
    (E E' : Free R M N) (h : E - E' ∈ relationSpan R M N) :
    E.sum (fun p c => c • project R M' N' (symbol R M' N' (A p.1) (B p.2))) =
      E'.sum (fun p c => c • project R M' N' (symbol R M' N' (A p.1) (B p.2))) := by
  rw [← map_project, ← map_project]
  exact congrArg (map A B) ((Submodule.Quotient.eq (relationSpan R M N)).mpr h)

/-- A linear map with the prescribed elementary action is the constructed quotient map. -/
theorem map_unique (A : M →ₗ[R] M') (B : N →ₗ[R] N')
    (T : Space R M N →ₗ[R] Space R M' N')
    (hT : ∀ (x : M) (y : N), T (project R M N (symbol R M N x y)) =
      project R M' N' (symbol R M' N' (A x) (B y))) : T = map A B := by
  have hfree : T.comp (project R M N) = (map A B).comp (project R M N) := by
    apply Finsupp.lhom_ext
    rintro ⟨x, y⟩ c
    change T (project R M N (Finsupp.single (x, y) c)) =
      map A B (project R M N (Finsupp.single (x, y) c))
    rw [← Finsupp.smul_single_one (x, y) c]
    change T (project R M N (c • symbol R M N x y)) =
      map A B (project R M N (c • symbol R M N x y))
    simp only [map_smul]
    exact congrArg (fun q => c • q) ((hT x y).trans (map_symbol A B x y).symm)
  apply LinearMap.ext
  intro q
  obtain ⟨E, rfl⟩ := (relationSpan R M N).mkQ_surjective q
  exact LinearMap.congr_fun hfree E

end NumStability.TensorPresentation
