/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.CoreOperatorNormCorrespondence
import ComputationalMathematics.Analysis.TensorProduct.NullaryEigenvector

/-!
# The nullary Hilbert tensor unit and all-arity operator norms

The fixed product core on an empty indexed tensor quotient agrees with the
ordinary scalar inner product under its canonical linear equivalence. This
gives a scalar linear isometry and makes the full nullary operator norm one,
even for a zero factor space. The positive-degree norm theorem then extends
to all natural degrees using this explicit unit convention.
-/

set_option autoImplicit false
noncomputable section
namespace NumStability.FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The actual nullary product core is the scalar Hilbert inner product. -/
theorem tensorCore_nullary_inner (c : InnerProductSpace.Core ℂ H)
    (x y : PiTensorProduct ℂ (fun _ : Fin 0 => H)) :
    (tensorCore c).inner x y =
      inner ℂ (PiTensorProduct.isEmptyEquiv (Fin 0) x) (PiTensorProduct.isEmptyEquiv (Fin 0) y) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin 0 => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin 0 => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin 0 => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin 0 => H)
  exact (PiTensorProduct.inner_isEmptyEquiv x y).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The actual scalar equivalence is a linear isometry for the fixed nullary core norm. -/
def nullaryScalarIsometry (c : InnerProductSpace.Core ℂ H) :
    letI := (tensorCore (ι := Fin 0) c).toNormedAddCommGroup
    letI := innerProductSpace (tensorCore (ι := Fin 0) c)
    PiTensorProduct ℂ (fun _ : Fin 0 => H) ≃ₗᵢ[ℂ] ℂ := by
  letI := (tensorCore (ι := Fin 0) c).toNormedAddCommGroup
  letI := innerProductSpace (tensorCore (ι := Fin 0) c)
  exact (PiTensorProduct.isEmptyEquiv (Fin 0)).isometryOfInner
    (fun x y => (tensorCore_nullary_inner c x y).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The isometry retains exactly the canonical scalar linear equivalence. -/
theorem nullaryScalarIsometry_toLinearEquiv (c : InnerProductSpace.Core ℂ H) :
    letI := (tensorCore (ι := Fin 0) c).toNormedAddCommGroup
    letI := innerProductSpace (tensorCore (ι := Fin 0) c)
    (nullaryScalarIsometry c).toLinearEquiv = PiTensorProduct.isEmptyEquiv (Fin 0) := by
  let := (tensorCore (ι := Fin 0) c).toNormedAddCommGroup
  let := innerProductSpace (tensorCore (ι := Fin 0) c)
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed nullary norm is the ordinary absolute value in scalar coordinates. -/
theorem tensorNorm_nullary (c : InnerProductSpace.Core ℂ H)
    (x : PiTensorProduct ℂ (fun _ : Fin 0 => H)) :
    (tensorCore c).toNormedAddCommGroup.norm x =
      ‖PiTensorProduct.isEmptyEquiv (Fin 0) x‖ := by
  let := (tensorCore (ι := Fin 0) c).toNormedAddCommGroup
  let := innerProductSpace (tensorCore (ι := Fin 0) c)
  exact (nullaryScalarIsometry c).norm_map x |>.symm

/-- Every empty elementary tensor is a unit vector in the actual product Hilbert norm. -/
theorem tensorNorm_nullary_tprod (c : InnerProductSpace.Core ℂ H) (u : Fin 0 → H) :
    (tensorCore c).toNormedAddCommGroup.norm (PiTensorProduct.tprod ℂ u) = 1 := by
  rw [tensorNorm_nullary, nullary_tensor_scalar, norm_one]

set_option backward.isDefEq.respectTransparency false in
/-- Every full nullary factorwise operator has norm one, without a nonzero factor-space premise. -/
theorem tensorOpNorm_nullary (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    tensorOpNorm c (PiTensorProduct.map (fun _ : Fin 0 => A)) = 1 := by
  let T := PiTensorProduct ℂ (fun _ : Fin 0 => H)
  let := tensorFiniteDimensional (H := H) (ι := Fin 0)
  let := (tensorCore (ι := Fin 0) c).toNormedAddCommGroup
  let := innerProductSpace (tensorCore (ι := Fin 0) c)
  let : NormedSpace ℂ T := (innerProductSpace (tensorCore (ι := Fin 0) c)).toNormedSpace
  rw [nullary_tensor_map_eq_id]
  change ‖ContinuousLinearMap.id ℂ T‖ = 1
  let e := nullaryScalarIsometry c
  have : Nontrivial T := e.symm.injective.nontrivial
  exact ContinuousLinearMap.norm_id

/-- The full tensor norm formula at every natural degree, with the scalar nullary unit. -/
theorem tensorOpNorm_power_all (c : InnerProductSpace.Core ℂ H)
    (A : H →ₗ[ℂ] H) (k : ℕ) :
    tensorOpNorm c (PiTensorProduct.map (fun _ : Fin k => A)) = opNorm c A ^ k := by
  by_cases hk : 0 < k
  · exact tensorOpNorm_power c A k hk
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    rw [tensorOpNorm_nullary, pow_zero]

/-- For a zero factor space the nullary norm is one and every positive-degree norm is zero. -/
theorem tensorOpNorm_zero_space_all [Subsingleton H] (c : InnerProductSpace.Core ℂ H)
    (A : H →ₗ[ℂ] H) (k : ℕ) :
    tensorOpNorm c (PiTensorProduct.map (fun _ : Fin k => A)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    rw [tensorOpNorm_nullary, ite_eq_left rfl]
  · rw [ite_eq_right hk]
    exact tensorOpNorm_eq_zero_of_subsingleton c A k (Nat.pos_of_ne_zero hk)
section Ordinary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary product Hilbert norms obey the same explicit all-arity unit convention. -/
theorem tensorOpNorm_power_all_ordinary (A : E →ₗ[ℂ] E) (k : ℕ) :
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => E)
    letI := tensorFiniteDimensional (H := E) (ι := Fin k)
    ‖(PiTensorProduct.map (fun _ : Fin k => A)).toContinuousLinearMap‖ =
      ‖A.toContinuousLinearMap‖ ^ k := by
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => E)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => E)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => E)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => E)
  let := tensorFiniteDimensional (H := E) (ι := Fin k)
  have h := tensorOpNorm_power_all (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E) A k
  rw [tensorOpNorm_toCore, opNorm_toCore] at h
  exact h
end Ordinary
end NumStability.FiniteCoreOperators
