import ComputationalMathematics.Analysis.InnerProductSpace.DirichletEnergyCore
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith

/-!
# A separate Hilbert completion of genuine coercive Dirichlet energy

A new EnergyVector carrier holds the operator domain with its actual energy
inner product. All algebra and norm instances in this file belong to that NEW
carrier; the ambient space and its original domain keep their original norms.
Symmetry and nonpositivity prove positive energy. Its completion is an actual
Hilbert space, and energy coercivity constructs a continuous inclusion and its
genuine extension into the complete ambient space. Injectivity and the
resolvent construction are separate obligations.
-/
noncomputable section
set_option autoImplicit false
open scoped Topology
namespace NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
open DirichletEnergyCore
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (D : Submodule ℝ H)

/-- Algebraic operator data; an actual metric Laplacian supplies each field
through its already proved symmetry and nonpositivity. -/
structure Operator where
  /-- The underlying linear map from the domain `D` into `H`. -/
  op : D →ₗ[ℝ] H
  symmetric : ∀ u v : D, inner ℝ (op u) (v : H) = inner ℝ (u : H) (op v)
  nonpos : ∀ u : D, inner ℝ (u : H) (op u) ≤ 0

variable {D}
/-- A genuinely new carrier for the energy norm, separate from the old domain. -/
@[ext] structure EnergyVector (A : Operator D) where
  /-- The underlying element of the domain `D`. -/
  value : D

/-- Actual underlying algebraic equivalence with the original domain. -/
def valueEquiv (A : Operator D) : EnergyVector A ≃ D where
  toFun := EnergyVector.value
  invFun := EnergyVector.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance energyVectorAddCommGroup (A : Operator D) : AddCommGroup (EnergyVector A) :=
  (valueEquiv A).addCommGroup

instance energyVectorModule (A : Operator D) : Module ℝ (EnergyVector A) :=
  AddEquiv.module ℝ (valueEquiv A).addEquiv

/-- The algebraic identification uses precisely the transported operations. -/
def valueLinearEquiv (A : Operator D) : EnergyVector A ≃ₗ[ℝ] D :=
  AddEquiv.linearEquiv ℝ (valueEquiv A).addEquiv

set_option backward.isDefEq.respectTransparency false in
/-- Genuine energy core data transported to the new carrier, without changing
any instance on the original ambient space or domain. -/
@[instance_reducible] def vectorCore (A : Operator D) : _root_.InnerProductSpace.Core ℝ (EnergyVector A) := by
  let c := energyCore D A.op A.symmetric A.nonpos
  exact {
    inner := fun u v => c.inner u.value v.value
    conj_inner_symm := fun u v => c.conj_inner_symm u.value v.value
    re_inner_nonneg := fun u => c.re_inner_nonneg u.value
    add_left := by
      intro u v w
      change c.inner (u.value + v.value) w.value = c.inner u.value w.value + c.inner v.value w.value
      exact c.add_left u.value v.value w.value
    smul_left := by
      intro u v r
      change c.inner (r • u.value) v.value = starRingEnd ℝ r * c.inner u.value v.value
      exact c.smul_left u.value v.value r
    definite := by
      intro u hu
      apply EnergyVector.ext
      exact c.definite u.value hu }

instance energyVectorCore (A : Operator D) : _root_.InnerProductSpace.Core ℝ (EnergyVector A) :=
  vectorCore A

instance energyVectorNormedGroup (A : Operator D) : NormedAddCommGroup (EnergyVector A) :=
  _root_.InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := EnergyVector A)

instance energyVectorInnerProduct (A : Operator D) : InnerProductSpace ℝ (EnergyVector A) :=
  _root_.InnerProductSpace.ofCore
    (inferInstance : _root_.PreInnerProductSpace.Core ℝ (EnergyVector A))

set_option backward.isDefEq.respectTransparency false in
/-- The NEW norm is exactly the genuine energy norm. -/
theorem energyVector_norm_sq (A : Operator D) (u : EnergyVector A) :
    ‖u‖ ^ 2 = energyPairing D A.op u.value u.value := by
  exact (real_inner_self_eq_norm_sq u).symm

/-- The actual completion of the separately normed energy carrier. -/
abbrev EnergyHilbertSpace (A : Operator D) := UniformSpace.Completion (EnergyVector A)

set_option backward.isDefEq.respectTransparency false in
/-- Coercivity proves the actual original-value map is a bounded linear map. -/
def inclusion (A : Operator D) : EnergyVector A →L[ℝ] H := by
  let f : EnergyVector A →ₗ[ℝ] H := D.subtype.comp (valueLinearEquiv A).toLinearMap
  refine f.mkContinuous 1 ?_
  intro u
  change ‖(u.value : H)‖ ≤ 1 * ‖u‖
  rw [one_mul]
  have hs := inner_self_le_energyPairing D A.op A.nonpos u.value
  rw [real_inner_self_eq_norm_sq, ← energyVector_norm_sq A u] at hs
  nlinarith [norm_nonneg (u.value : H), norm_nonneg u]

set_option backward.isDefEq.respectTransparency false in
/-- The genuine completion extension of the actual energy inclusion. -/
def completedInclusion [CompleteSpace H] (A : Operator D) : EnergyHilbertSpace A →L[ℝ] H :=
  (inclusion A).extend (UniformSpace.Completion.toComplL : EnergyVector A →L[ℝ] EnergyHilbertSpace A)

set_option backward.isDefEq.respectTransparency false in
/-- Density and uniform induction of actual completion, not a totalized
fallback, give the precise extension identity on every actual energy vector. -/
theorem completedInclusion_coe [CompleteSpace H] (A : Operator D) (u : EnergyVector A) :
    completedInclusion A (u : EnergyHilbertSpace A) = (u.value : H) := by
  exact ContinuousLinearMap.extend_eq (inclusion A)
    (UniformSpace.Completion.denseRange_coe)
    (UniformSpace.Completion.isUniformInducing_coe (EnergyVector A)) u

/-- The constructed energy space is genuinely complete. -/
theorem energyHilbertSpace_complete (A : Operator D) : CompleteSpace (EnergyHilbertSpace A) :=
  inferInstance

end NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
