/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.CoreOperatorNorm
import ComputationalMathematics.Analysis.InnerProductSpace.CoreOperatorEquations
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductOperatorNorm

/-!
# Core and ordinary operator norms

Extracting a definite core preserves the ordinary factor norm and the entire
indexed product scalar form. The corresponding full operator norms agree by
their all-vector bounds. Conversely every definite core supplies its complete
finite Hilbert structure with the prescribed induced norm.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NumStability.FiniteCoreOperators

section Form
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar form of a definite core as an actual sesquilinear map. -/
def coreForm (c : InnerProductSpace.Core ℂ E) : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  innerₛₗ ℂ

variable [FiniteDimensional ℂ E]

set_option backward.isDefEq.respectTransparency false in
/-- On the zero vector space every actual operator has norm zero. -/
theorem opNorm_eq_zero_of_subsingleton [Subsingleton E]
    (c : InnerProductSpace.Core ℂ E) (A : E →ₗ[ℂ] E) : opNorm c A = 0 := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ E := (innerProductSpace c).toNormedSpace
  exact norm_eq_zero.mpr (Subsingleton.elim A.toContinuousLinearMap 0)
end Form

section TensorForm
variable {H ι : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι]

omit [Fintype ι] in
/-- Product scalar forms agreeing on elementary tensors agree everywhere on the quotient. -/
theorem tensorCore_inner_ext
    (c d : InnerProductSpace.Core ℂ (PiTensorProduct ℂ (fun _ : ι => H)))
    (h : ∀ u v, c.inner (PiTensorProduct.tprod ℂ u) (PiTensorProduct.tprod ℂ v) =
      d.inner (PiTensorProduct.tprod ℂ u) (PiTensorProduct.tprod ℂ v)) : c.inner = d.inner := by
  funext x y
  change coreForm c x y = coreForm d x y
  refine PiTensorProduct.induction_on x ?_ ?_
  · intro r u
    refine PiTensorProduct.induction_on y ?_ ?_
    · intro s v
      simp only [map_smulₛₗ, LinearMap.smul_apply]
      have hp : coreForm c (PiTensorProduct.tprod ℂ u) (PiTensorProduct.tprod ℂ v) =
          coreForm d (PiTensorProduct.tprod ℂ u) (PiTensorProduct.tprod ℂ v) := h u v
      exact congrArg (fun z : ℂ => (RingHom.id ℂ) s • (starRingEnd ℂ) r • z) hp
    · intro y z hy hz
      simpa only [map_add, map_smulₛₗ, LinearMap.smul_apply, smul_add] using congrArg₂ (· + ·) hy hz
  · intro x z hx hz
    simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hx hz

variable [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed tensor core has the prescribed product inner rule. -/
theorem tensorCore_tprod (c : InnerProductSpace.Core ℂ H) (u v : ι → H) :
    (tensorCore c).inner (PiTensorProduct.tprod ℂ u) (PiTensorProduct.tprod ℂ v) =
      ∏ i, c.inner (u i) (v i) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact PiTensorProduct.productInner_tprod u v

set_option backward.isDefEq.respectTransparency false in
/-- A positive-degree tensor power of a zero space has actual operator norm zero. -/
theorem tensorOpNorm_eq_zero_of_subsingleton [Subsingleton H]
    (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) (k : ℕ) (hk : 0 < k) :
    tensorOpNorm c (PiTensorProduct.map (fun _ : Fin k => A)) = 0 := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  let := tensorFiniteDimensional (H := H) (ι := Fin k)
  have : Subsingleton (PiTensorProduct ℂ (fun _ : Fin k => H)) := ⟨fun x y =>
    (PiTensorProduct.eq_zero_of_subsingleton_factor (M := fun _ : Fin k => H) (⟨0,hk⟩ : Fin k) x).trans
      (PiTensorProduct.eq_zero_of_subsingleton_factor (M := fun _ : Fin k => H) (⟨0,hk⟩ : Fin k) y).symm⟩
  exact opNorm_eq_zero_of_subsingleton _ _
end TensorForm

section Ordinary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- Equality of vector norms identifies the full induced operator norms. -/
theorem opNorm_eq_ordinary (c : InnerProductSpace.Core ℂ H)
    (hn : ∀ x, c.toNormedAddCommGroup.norm x = ‖x‖) (A : H →ₗ[ℂ] H) :
    opNorm c A = ‖A.toContinuousLinearMap‖ := by
  apply le_antisymm
  · apply opNorm_le_bound c A _ (norm_nonneg _)
    intro x
    rw [hn, hn]
    exact A.toContinuousLinearMap.le_opNorm x
  · apply A.toContinuousLinearMap.opNorm_le_bound (opNorm_nonneg c A)
    intro x
    have h := opNorm_apply_le c A x
    simpa only [hn] using! h

/-- Extracting the ordinary definite core preserves the actual factor operator norm. -/
theorem opNorm_toCore (A : H →ₗ[ℂ] H) :
    opNorm (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H) A =
      ‖A.toContinuousLinearMap‖ :=
  opNorm_eq_ordinary _ norm_toCore A

variable {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- The extracted-core tensor product has the original product scalar form on every vector. -/
theorem tensorCore_toCore_inner :
    (tensorCore (ι := ι) (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H)).inner =
      PiTensorProduct.productInner (M := fun _ : ι => H) := by
  apply tensorCore_inner_ext _ (PiTensorProduct.productInnerCore (M := fun _ : ι => H))
  intro u v
  have hc : (tensorCore (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H)).inner
      (PiTensorProduct.tprod ℂ u) (PiTensorProduct.tprod ℂ v) =
      ∏ i, inner ℂ (u i) (v i) := tensorCore_tprod _ u v
  exact hc.trans (PiTensorProduct.productInner_tprod u v).symm

set_option backward.isDefEq.respectTransparency false in
/-- The extracted-core tensor norm is the original prescribed product Hilbert norm. -/
theorem tensorNorm_toCore (x : PiTensorProduct ℂ (fun _ : ι => H)) :
    (tensorCore (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H)).toNormedAddCommGroup.norm x =
      (PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)).norm x := by
  change Real.sqrt (Complex.re ((tensorCore (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H)).inner x x)) =
    Real.sqrt (Complex.re (PiTensorProduct.productInner x x))
  rw [tensorCore_toCore_inner]

set_option backward.isDefEq.respectTransparency false in
/-- The entire tensor operator norm is unchanged by extracting the factor core. -/
theorem tensorOpNorm_toCore
    (A : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H)) :
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => H)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => H)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : ι => H)
    letI := tensorFiniteDimensional (H := H) (ι := ι)
    tensorOpNorm (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H) A =
      ‖A.toContinuousLinearMap‖ := by
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : ι => H)
  let := tensorFiniteDimensional (H := H) (ι := ι)
  exact opNorm_eq_ordinary (tensorCore (ι := ι)
    (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H)) tensorNorm_toCore A

set_option backward.isDefEq.respectTransparency false in
/-- The underlying Hilbert spaces satisfy the same full tensor operator-norm formula. -/
theorem tensorOpNorm_power_ordinary (A : H →ₗ[ℂ] H) (k : ℕ) (hk : 0 < k) :
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
    letI := tensorFiniteDimensional (H := H) (ι := Fin k)
    ‖(PiTensorProduct.map (fun _ : Fin k => A)).toContinuousLinearMap‖ =
      ‖A.toContinuousLinearMap‖ ^ k := by
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
  let := tensorFiniteDimensional (H := H) (ι := Fin k)
  have h := tensorOpNorm_power (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H) A k hk
  rw [tensorOpNorm_toCore, opNorm_toCore] at h
  exact h
end Ordinary
end NumStability.FiniteCoreOperators
