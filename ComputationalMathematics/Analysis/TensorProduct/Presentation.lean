/-
SPDX-License-Identifier: MIT
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The free-module presentation of a tensor product

The free module on pairs is quotiented by the span of both scalar-transfer
and both additivity relations. `bilinear` constructs the actual bilinear map
of generator classes in that quotient. This is an explicit presentation;
no identification with another tensor-product carrier is assumed.
`canonicalEquiv` subsequently proves the correspondence with Mathlib's actual
tensor product, with inverse supplied by its bilinear universal property.
-/

set_option autoImplicit false
noncomputable section

namespace NumStability.TensorPresentation

variable (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The free module of finitely supported formal sums of pairs. -/
abbrev Free := (M × N) →₀ R

/-- A formal elementary symbol, before imposing relations. -/
def symbol (x : M) (y : N) : Free R M N := Finsupp.single (x, y) 1

/-- All scalar and additive relation vectors, in the free module. -/
def relations : Set (Free R M N) :=
  {r | (∃ (a : R) (x : M) (y : N),
          r = a • symbol R M N x y - symbol R M N (a • x) y) ∨
       (∃ (a : R) (x : M) (y : N),
          r = a • symbol R M N x y - symbol R M N x (a • y)) ∨
       (∃ (x₁ x₂ : M) (y : N),
          r = symbol R M N x₁ y + symbol R M N x₂ y - symbol R M N (x₁ + x₂) y) ∨
       (∃ (x : M) (y₁ y₂ : N),
          r = symbol R M N x y₁ + symbol R M N x y₂ - symbol R M N x (y₁ + y₂))}

/-- The linear closure of the four relation families. -/
def relationSpan : Submodule R (Free R M N) := Submodule.span R (relations R M N)

/-- The actual quotient module by all four relation families. -/
abbrev Space := Free R M N ⧸ relationSpan R M N

/-- The linear quotient projection. -/
def project : Free R M N →ₗ[R] Space R M N := (relationSpan R M N).mkQ

variable {R M N}

/-- Every prescribed relation is killed by the actual quotient projection. -/
theorem project_relation_zero {r : Free R M N} (hr : r ∈ relations R M N) :
    project R M N r = 0 :=
  (Submodule.Quotient.mk_eq_zero (relationSpan R M N)).mpr (Submodule.subset_span hr)

private theorem project_symbol_smul_left (a : R) (x : M) (y : N) :
    project R M N (symbol R M N (a • x) y) = a • project R M N (symbol R M N x y) := by
  have h := project_relation_zero (R := R) (M := M) (N := N)
    (show a • symbol R M N x y - symbol R M N (a • x) y ∈ relations R M N from
      Or.inl ⟨a, x, y, rfl⟩)
  symm
  apply sub_eq_zero.mp
  simpa only [map_sub, map_smul] using h

private theorem project_symbol_smul_right (a : R) (x : M) (y : N) :
    project R M N (symbol R M N x (a • y)) = a • project R M N (symbol R M N x y) := by
  have h := project_relation_zero (R := R) (M := M) (N := N)
    (show a • symbol R M N x y - symbol R M N x (a • y) ∈ relations R M N from
      Or.inr (Or.inl ⟨a, x, y, rfl⟩))
  symm
  apply sub_eq_zero.mp
  simpa only [map_sub, map_smul] using h

private theorem project_symbol_add_left (x₁ x₂ : M) (y : N) :
    project R M N (symbol R M N (x₁ + x₂) y) =
      project R M N (symbol R M N x₁ y) + project R M N (symbol R M N x₂ y) := by
  have h := project_relation_zero (R := R) (M := M) (N := N)
    (show symbol R M N x₁ y + symbol R M N x₂ y - symbol R M N (x₁ + x₂) y ∈
      relations R M N from Or.inr (Or.inr (Or.inl ⟨x₁, x₂, y, rfl⟩)))
  symm
  apply sub_eq_zero.mp
  simpa only [map_sub, map_add] using h

private theorem project_symbol_add_right (x : M) (y₁ y₂ : N) :
    project R M N (symbol R M N x (y₁ + y₂)) =
      project R M N (symbol R M N x y₁) + project R M N (symbol R M N x y₂) := by
  have h := project_relation_zero (R := R) (M := M) (N := N)
    (show symbol R M N x y₁ + symbol R M N x y₂ - symbol R M N x (y₁ + y₂) ∈
      relations R M N from Or.inr (Or.inr (Or.inr ⟨x, y₁, y₂, rfl⟩)))
  symm
  apply sub_eq_zero.mp
  simpa only [map_sub, map_add] using h

variable (R M N)

/-- The generator classes form an actual bundled bilinear map. -/
def bilinear : M →ₗ[R] N →ₗ[R] Space R M N where
  toFun x :=
    { toFun := fun y => project R M N (symbol R M N x y)
      map_add' := fun y₁ y₂ => project_symbol_add_right x y₁ y₂
      map_smul' := fun a y => project_symbol_smul_right a x y }
  map_add' x₁ x₂ := by ext y; exact project_symbol_add_left x₁ x₂ y
  map_smul' a x := by ext y; exact project_symbol_smul_left a x y

@[simp]
theorem bilinear_apply (x : M) (y : N) :
    bilinear R M N x y = project R M N (symbol R M N x y) := rfl

variable {R M N} {P : Type*} [AddCommGroup P] [Module R P]

/-- Linear extension from formal symbols of any actual bilinear map. -/
def freeLift (B : M →ₗ[R] N →ₗ[R] P) : Free R M N →ₗ[R] P :=
  Finsupp.linearCombination R (fun p : M × N => B p.1 p.2)

@[simp]
theorem freeLift_symbol (B : M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) :
    freeLift B (symbol R M N x y) = B x y := by
  simp [freeLift, symbol]

private theorem relationSpan_le_ker_freeLift (B : M →ₗ[R] N →ₗ[R] P) :
    relationSpan R M N ≤ LinearMap.ker (freeLift B) := by
  apply Submodule.span_le.mpr
  intro r hr
  rcases hr with ⟨a, x, y, rfl⟩ | ⟨a, x, y, rfl⟩ | ⟨x₁, x₂, y, rfl⟩ | ⟨x, y₁, y₂, rfl⟩ <;>
    simp [LinearMap.mem_ker, freeLift_symbol, LinearMap.add_apply, LinearMap.smul_apply]

/-- Descent of a bilinear map to the explicit quotient, with all relations checked. -/
def lift (B : M →ₗ[R] N →ₗ[R] P) : Space R M N →ₗ[R] P :=
  (relationSpan R M N).liftQ (freeLift B) (relationSpan_le_ker_freeLift B)

@[simp]
theorem lift_project (B : M →ₗ[R] N →ₗ[R] P) (E : Free R M N) :
    lift B (project R M N E) = freeLift B E := rfl


theorem lift_symbol (B : M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) :
    lift B (project R M N (symbol R M N x y)) = B x y := by simp

variable (R M N)

/-- The forward map sends every formal pair to the corresponding Mathlib tensor. -/
def toTensorProduct : Space R M N →ₗ[R] TensorProduct R M N :=
  lift (TensorProduct.mk R M N)

/-- The inverse map comes from the proved bilinearity of the quotient classes. -/
def fromTensorProduct : TensorProduct R M N →ₗ[R] Space R M N :=
  TensorProduct.lift (bilinear R M N)

private theorem toTensorProduct_comp_fromTensorProduct :
    (toTensorProduct R M N).comp (fromTensorProduct R M N) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  simp [toTensorProduct, fromTensorProduct]

private theorem fromTensorProduct_comp_toTensorProduct :
    (fromTensorProduct R M N).comp (toTensorProduct R M N) = LinearMap.id := by
  have hfree : ((fromTensorProduct R M N).comp (toTensorProduct R M N)).comp
      (project R M N) = project R M N := by
    apply Finsupp.lhom_ext
    intro p c
    simp [toTensorProduct, fromTensorProduct, freeLift, symbol]
    rw [← map_smul, Finsupp.smul_single_one]
  apply LinearMap.ext
  intro q
  obtain ⟨E, rfl⟩ := (relationSpan R M N).mkQ_surjective q
  exact LinearMap.congr_fun hfree E

/-- The actual canonical linear equivalence, proved using both generator maps. -/
def canonicalEquiv : Space R M N ≃ₗ[R] TensorProduct R M N :=
  LinearEquiv.ofLinearMap (toTensorProduct R M N) (fromTensorProduct R M N)
    (toTensorProduct_comp_fromTensorProduct R M N)
    (fromTensorProduct_comp_toTensorProduct R M N)

@[simp]
theorem canonicalEquiv_project (E : Free R M N) :
    canonicalEquiv R M N (project R M N E) =
      Finsupp.linearCombination R (fun p : M × N => TensorProduct.tmul R p.1 p.2) E := rfl


theorem canonicalEquiv_symbol (x : M) (y : N) :
    canonicalEquiv R M N (project R M N (symbol R M N x y)) = TensorProduct.tmul R x y := by
  simp [symbol]

/-- The inverse is the actual map produced by `TensorProduct.lift`. -/
theorem canonicalEquiv_symm_toLinearMap :
    (canonicalEquiv R M N).symm.toLinearMap = TensorProduct.lift (bilinear R M N) := rfl

@[simp]
theorem canonicalEquiv_symm_tmul (x : M) (y : N) :
    (canonicalEquiv R M N).symm (TensorProduct.tmul R x y) =
      project R M N (symbol R M N x y) := rfl

end NumStability.TensorPresentation
