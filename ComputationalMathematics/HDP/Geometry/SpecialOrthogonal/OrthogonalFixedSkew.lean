import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalLocalFiber

/-!
# Fixed skew model for the actual orthogonality derivative

Left translation by an orthogonal matrix identifies the fixed skew-adjoint
submodule with the kernel of the actual symmetric-codomain derivative. The
inverse is multiplication by the transpose. Reparametrizing the actual local
implicit fiber yields a smooth local parametrization in that fixed model,
including dimensions zero and one. No global atlas or Ricci assertion is made.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology ContDiff
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFixedSkew
open OrthogonalLinearization SymmetricConstraintCalculus OrthogonalLocalFiber
/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional

/-- The fixed real skew-adjoint matrix model. -/
abbrev Skew (n : ℕ) := ↥(skewAdjointMatricesSubmodule (1 : Mat n))

theorem mem_skew_iff {n : ℕ} (K : Mat n) :
    K ∈ skewAdjointMatricesSubmodule (1 : Mat n) ↔ K.transpose = -K := by
  simp [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

/-- Symmetric-codomain projection does not change the actual linearization. -/
theorem derivative_val {n : ℕ} (A X : Mat n) :
    (derivative A X).val = orthogonalityLinearization A X :=
  symmetrize_of_symmetric _ (linearization_symmetric A X)

/-- The symmetric derivative has exactly the genuine linearization kernel. -/
theorem derivative_eq_zero_iff {n : ℕ} (A X : Mat n) :
    derivative A X = 0 ↔ orthogonalityLinearization A X = 0 := by
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    simpa only [derivative_val, Submodule.coe_zero] using hh
  · intro h
    apply Subtype.ext
    simpa only [derivative_val, Submodule.coe_zero] using h

/-- The actual linear equivalence K↦AK, with inverse X↦AᵀX. -/
def skewKernelEquiv {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Skew n ≃ₗ[ℝ] (derivative A).ker where
  toFun K := ⟨A * K.val, by
    change derivative A (A * K.val) = 0
    rw [derivative_eq_zero_iff, linearization_mul A hA K.val,
      (mem_skew_iff _).mp K.property, add_neg_cancel]⟩
  invFun X := ⟨A.transpose * X.val, by
    apply (mem_skew_iff _).mpr
    exact (canonical_skew_factor A hA X.val
      ((derivative_eq_zero_iff A X.val).mp X.property)).1⟩
  left_inv K := by
    apply Subtype.ext
    change A.transpose * (A * K.val) = K.val
    rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA, one_mul]
  right_inv X := by
    apply Subtype.ext
    exact reconstruct_from_transpose_mul A hA X.val
  map_add' K L := by
    apply Subtype.ext
    exact Matrix.mul_add A K.val L.val
  map_smul' r K := by
    apply Subtype.ext
    exact Matrix.mul_smul A r K.val

@[simp] theorem skewKernelEquiv_apply {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (K : Skew n) :
    (skewKernelEquiv A hA K).val = A * K.val := rfl

@[simp] theorem skewKernelEquiv_symm_apply {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : (derivative A).ker) :
    ((skewKernelEquiv A hA).symm X).val = A.transpose * X.val := rfl

/-- Finite-dimensional continuity bundles the same actual inverse pair. -/
def skewKernelContinuousEquiv {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Skew n ≃L[ℝ] (derivative A).ker :=
  (skewKernelEquiv A hA).toContinuousLinearEquiv

/-- The ambient derivative of the fixed-model local parametrization. -/
def leftTranslateSkew {n : ℕ} (A : Mat n) : Skew n →L[ℝ] Mat n :=
  ((LinearMap.mulLeft ℝ A).comp
    (skewAdjointMatricesSubmodule (1 : Mat n)).subtype).toContinuousLinearMap

@[simp] theorem leftTranslateSkew_apply {n : ℕ} (A : Mat n) (K : Skew n) :
    leftTranslateSkew A K = A * K.val := rfl

theorem kernelSubtype_comp_skewKernelContinuousEquiv {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (derivative A).ker.subtypeL.comp (skewKernelContinuousEquiv A hA).toContinuousLinearMap =
      leftTranslateSkew A := by
  ext K
  rfl

/-- The actual implicit orthogonal fiber can use one fixed skew model.
The derivative is the genuine ambient translation K↦AK, and every nearby
orthogonal matrix is represented. -/
theorem exists_fixed_skew_local_fiber {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ g : Skew n → Mat n,
      g 0 = A ∧ HasStrictFDerivAt g (leftTranslateSkew A) 0 ∧
      ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ K in 𝓝 (0 : Skew n), g K ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (∀ᶠ B in 𝓝 A, B ∈ Matrix.orthogonalGroup (Fin n) ℝ →
        ∃ K : Skew n, g K = B) := by
  obtain ⟨χ, g, _hχfst, _hχA, _hχsource, hg0, hgDeriv, hgSmooth, hgOrth, hgComplete⟩ :=
    exists_local_fiber A hA
  let e := skewKernelContinuousEquiv A hA
  refine ⟨g ∘ e, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, map_zero] using hg0
  · have hh : HasStrictFDerivAt g (derivative A).ker.subtypeL (e 0) := by
      simpa only [map_zero] using hgDeriv
    have hc := hh.comp 0 e.toContinuousLinearMap.hasStrictFDerivAt
    simpa only [kernelSubtype_comp_skewKernelContinuousEquiv] using! hc
  · have hh : ContDiffAt ℝ ∞ g (e 0) := by simpa only [map_zero] using hgSmooth
    exact hh.comp 0 e.contDiff.contDiffAt
  · exact (e.continuous.tendsto 0).eventually (by simpa only [map_zero] using hgOrth)
  · filter_upwards [hgComplete] with B hB hBO
    obtain ⟨z, hz⟩ := hB hBO
    exact ⟨e.symm z, by simpa only [Function.comp_apply, e.apply_symm_apply] using hz⟩

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFixedSkew
