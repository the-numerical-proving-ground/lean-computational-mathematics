import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothInclusion
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Actual inclusion derivatives and the orthogonality kernel

The actual derivative is restricted to
the genuine constraint kernel. The existing algebraic skew/kernel equivalence
then gives its actual left readout and proves surjectivity by finite dimension.
No derivative formula for the selected chart is assumed or asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold

namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentKernel

open OrthogonalLinearization SymmetricConstraintCalculus OrthogonalLocalFiber
  OrthogonalFixedSkew OrthogonalLocalChart OrthogonalSmoothInclusion

/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional

section Generic

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Skew n) M]

/-- The actual manifold derivative, typed on the existing underlying model.
This does not add a norm instance to the abstract tangent fiber. -/
def actualDerivative (f : M → Mat n) (A : M) : Skew n →L[ℝ] Mat n :=
  (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) f A : Skew n →L[ℝ] Mat n)

omit [TopologicalSpace M] [ChartedSpace (Skew n) M] in
/-- The genuine symmetric-codomain constraint is constant on an actual
orthogonal-valued map. The constant is its actual value at the selected point. -/
theorem constraint_comp_eq_const (f : M → Mat n)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M) :
    symmetricConstraint ∘ f = fun _ => symmetricConstraint (f A) := by
  funext B
  exact constraint_eq ⟨f A, horth A⟩ ⟨f B, horth B⟩

/-- Differentiate the actual constant constraint through the actual inclusion
map. No parametrization or selected-coordinate derivative is substituted. -/
theorem derivative_comp_actualDerivative_eq_zero (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M) :
    (derivative (f A)).comp (actualDerivative f A) = 0 := by
  have hc : HasMFDerivAt (𝓘(ℝ, Mat n)) (𝓘(ℝ, Sym n))
      symmetricConstraint (f A) (derivative (f A)) :=
    (hasStrictFDerivAt_symmetricConstraint (f A)).hasFDerivAt.hasMFDerivAt
  have hi := (hf A).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hchain := hc.comp A hi.hasMFDerivAt
  have heq := hchain.mfderiv
  rw [constraint_comp_eq_const f horth A, mfderiv_const] at heq
  exact heq.symm

theorem actualDerivative_mem_kernel (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M) (v : Skew n) :
    actualDerivative f A v ∈ (derivative (f A)).ker := by
  change derivative (f A) (actualDerivative f A v) = 0
  have hh := congrArg (fun L : Skew n →L[ℝ] Sym n => L v)
    (derivative_comp_actualDerivative_eq_zero f hf horth A)
  simpa only [ContinuousLinearMap.comp_apply, zero_apply] using hh

/-- Restrict the actual derivative's codomain, retaining its actual values. -/
def kernelDerivative (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M) :
    Skew n →L[ℝ] (derivative (f A)).ker :=
  (actualDerivative f A).codRestrict (derivative (f A)).ker
    (actualDerivative_mem_kernel f hf horth A)

@[simp] theorem kernelDerivative_val (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M) (v : Skew n) :
    (kernelDerivative f hf horth A v).val = actualDerivative f A v := rfl

/-- Read the actual derivative in the existing algebraic left-trivialization.
The same `skewKernelContinuousEquiv` supplies its inverse readout. -/
def leftReadout (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M) :
    Skew n →L[ℝ] Skew n :=
  (skewKernelContinuousEquiv (f A) (horth A)).symm.toContinuousLinearMap.comp
    (kernelDerivative f hf horth A)

@[simp] theorem leftReadout_val (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M) (v : Skew n) :
    (leftReadout f hf horth A v).val = (f A).transpose * actualDerivative f A v := rfl

theorem leftReadout_injective (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M)
    (hinj : Function.Injective (actualDerivative f A)) :
    Function.Injective (leftReadout f hf horth A) := by
  intro v w hvw
  have hker : kernelDerivative f hf horth A v = kernelDerivative f hf horth A w :=
    (skewKernelContinuousEquiv (f A) (horth A)).symm.injective hvw
  exact hinj (congrArg Subtype.val hker)

/-- Finite-dimensional injectivity of the actual skew endomorphism gives its
surjectivity, without a positive-dimension hypothesis. -/
theorem leftReadout_bijective (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M)
    (hinj : Function.Injective (actualDerivative f A)) :
    Function.Bijective (leftReadout f hf horth A) := by
  have hi := leftReadout_injective f hf horth A hinj
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (leftReadout f hf horth A).toLinearMap)).mp hi⟩

/-- The actual left readout is a continuous linear equivalence on the fixed
model, proved from its actual derivative's injectivity. -/
def leftReadoutEquiv (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M)
    (hinj : Function.Injective (actualDerivative f A)) : Skew n ≃L[ℝ] Skew n :=
  (LinearEquiv.ofBijective (leftReadout f hf horth A).toLinearMap
    (leftReadout_bijective f hf horth A hinj)).toContinuousLinearEquiv

@[simp] theorem leftReadoutEquiv_apply (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M)
    (hinj : Function.Injective (actualDerivative f A)) (v : Skew n) :
    leftReadoutEquiv f hf horth A hinj v = leftReadout f hf horth A v := rfl

/-- The actual derivative itself is an equivalence onto the genuine kernel. -/
def kernelDerivativeEquiv (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M)
    (hinj : Function.Injective (actualDerivative f A)) :
    Skew n ≃L[ℝ] (derivative (f A)).ker :=
  (leftReadoutEquiv f hf horth A hinj).trans
    (skewKernelContinuousEquiv (f A) (horth A))

@[simp] theorem kernelDerivativeEquiv_apply (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M)
    (hinj : Function.Injective (actualDerivative f A)) (v : Skew n) :
    kernelDerivativeEquiv f hf horth A hinj v = kernelDerivative f hf horth A v := by
  exact (skewKernelContinuousEquiv (f A) (horth A)).apply_symm_apply
    (kernelDerivative f hf horth A v)

theorem actualDerivative_range_eq_kernel (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M)
    (hinj : Function.Injective (actualDerivative f A)) :
    (actualDerivative f A).range = (derivative (f A)).ker := by
  ext X
  constructor
  · rintro ⟨v, rfl⟩
    exact actualDerivative_mem_kernel f hf horth A v
  · intro hX
    obtain ⟨v, hv⟩ := (kernelDerivativeEquiv f hf horth A hinj).surjective ⟨X, hX⟩
    refine ⟨v, ?_⟩
    have hh := congrArg Subtype.val hv
    simpa only [kernelDerivativeEquiv_apply, kernelDerivative_val] using! hh

theorem reconstruct_actualDerivative (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ B, f B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : M) (v : Skew n) :
    f A * (leftReadout f hf horth A v).val = actualDerivative f A v := by
  rw [leftReadout_val]
  exact reconstruct_from_transpose_mul (f A) (horth A) (actualDerivative f A v)

end Generic

/-- The chosen smooth atlas on the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The derivative at `A` of the matrix inclusion of the orthogonal group, on the skew-symmetric
model. -/
abbrev orthogonalDerivative {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Skew n →L[ℝ] Mat n :=
  actualDerivative (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) A

/-- The derivative at `A` of the matrix inclusion of the special orthogonal group, on the
skew-symmetric model. -/
abbrev specialDerivative {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    Skew n →L[ℝ] Mat n :=
  actualDerivative (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) A

theorem orthogonalDerivative_mem_kernel {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : Skew n) :
    orthogonalDerivative A v ∈ (derivative (A : Mat n)).ker :=
  actualDerivative_mem_kernel _ (contMDiff_orthogonal_val n) (fun B => B.property) A v

theorem specialDerivative_mem_kernel {n : ℕ}
    (A : Frobenius.SpecialOrthogonal n) (v : Skew n) :
    specialDerivative A v ∈ (derivative A.val).ker :=
  actualDerivative_mem_kernel _ (contMDiff_special_val n)
    (fun B => (Frobenius.toO n B).property) A v

/-- The left-trivialized readout of the inclusion derivative at a point `A` of the orthogonal group,
as a continuous linear automorphism of the skew-symmetric matrices. -/
def orthogonalLeftReadout {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Skew n ≃L[ℝ] Skew n :=
  leftReadoutEquiv _ (contMDiff_orthogonal_val n) (fun B => B.property) A
    (orthogonal_mfderiv_val_injective A)

/-- The left-trivialized readout of the inclusion derivative at a point `A` of the special
orthogonal group, as a continuous linear automorphism of the skew-symmetric matrices. -/
def specialLeftReadout {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    Skew n ≃L[ℝ] Skew n :=
  leftReadoutEquiv _ (contMDiff_special_val n) (fun B => (Frobenius.toO n B).property) A
    (special_mfderiv_val_injective A)

/-- The inclusion derivative at a point `A` of the orthogonal group, as a continuous linear
equivalence onto the kernel of the derivative of the orthogonality constraint at `A`. -/
def orthogonalTangentKernelEquiv {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Skew n ≃L[ℝ] (derivative (A : Mat n)).ker :=
  kernelDerivativeEquiv _ (contMDiff_orthogonal_val n) (fun B => B.property) A
    (orthogonal_mfderiv_val_injective A)

/-- The inclusion derivative at a point `A` of the special orthogonal group, as a continuous linear
equivalence onto the kernel of the derivative of the orthogonality constraint at `A`. -/
def specialTangentKernelEquiv {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    Skew n ≃L[ℝ] (derivative A.val).ker :=
  kernelDerivativeEquiv _ (contMDiff_special_val n) (fun B => (Frobenius.toO n B).property) A
    (special_mfderiv_val_injective A)

theorem orthogonalDerivative_range_eq_kernel {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthogonalDerivative A).range = (derivative (A : Mat n)).ker :=
  actualDerivative_range_eq_kernel _ (contMDiff_orthogonal_val n)
    (fun B => B.property) A (orthogonal_mfderiv_val_injective A)

theorem specialDerivative_range_eq_kernel {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    (specialDerivative A).range = (derivative A.val).ker :=
  actualDerivative_range_eq_kernel _ (contMDiff_special_val n)
    (fun B => (Frobenius.toO n B).property) A (special_mfderiv_val_injective A)

@[simp] theorem orthogonalLeftReadout_val {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : Skew n) :
    (orthogonalLeftReadout A v).val = (A : Mat n).transpose * orthogonalDerivative A v := rfl

@[simp] theorem specialLeftReadout_val {n : ℕ} (A : Frobenius.SpecialOrthogonal n)
    (v : Skew n) :
    (specialLeftReadout A v).val = A.val.transpose * specialDerivative A v := rfl

@[simp] theorem orthogonalTangentKernelEquiv_val {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : Skew n) :
    (orthogonalTangentKernelEquiv A v).val = orthogonalDerivative A v := by
  exact congrArg Subtype.val (kernelDerivativeEquiv_apply _ _ _ A _ v)

@[simp] theorem specialTangentKernelEquiv_val {n : ℕ} (A : Frobenius.SpecialOrthogonal n)
    (v : Skew n) :
    (specialTangentKernelEquiv A v).val = specialDerivative A v := by
  exact congrArg Subtype.val (kernelDerivativeEquiv_apply _ _ _ A _ v)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentKernel
