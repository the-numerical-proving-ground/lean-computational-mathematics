/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.NumericalRadius
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Eigenvalue spectral radius and numerical radius

The spectral radius is the real supremum of the moduli of actual eigenvalues.
In finite dimension over the complex numbers this is a maximum whenever the
space is nontrivial. The empty eigenvalue set gives radius zero.
-/

set_option autoImplicit false
universe u

namespace NumStability.OperatorNumericalRadius

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every eigenvalue modulus is bounded by the numerical radius. -/
theorem norm_eigenvalue_le_radius (A : H →L[ℂ] H) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (A : H →ₗ[ℂ] H) μ) : ‖μ‖ ≤ radius A := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := norm_inner_apply_self_le A v
  have heigen : A v = μ • v := hv.apply_eq_smul
  rw [heigen, inner_smul_left, norm_mul, Complex.norm_conj, inner_self_eq_norm_sq_to_K] at h
  have hn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv.2) _
  have hh : ‖μ‖ * ‖v‖ ^ 2 ≤ radius A * ‖v‖ ^ 2 := by simpa using h
  exact (mul_le_mul_iff_left₀ hn).mp hh

/-- Nonnegativity, including the empty-eigenvalue case. -/
theorem eigenvalueRadius_nonneg (A : H →ₗ[ℂ] H) : 0 ≤ eigenvalueRadius A := by
  apply Real.sSup_nonneg
  rintro r ⟨μ, _, rfl⟩
  exact norm_nonneg _

variable [FiniteDimensional ℂ H]

/-- The spectral-radius defining set is bounded above by the numerical radius. -/
theorem eigenvalue_moduli_bddAbove (A : H →ₗ[ℂ] H) :
    BddAbove {r : ℝ | ∃ μ : ℂ, Module.End.HasEigenvalue A μ ∧ r = ‖μ‖} := by
  refine ⟨radius A.toContinuousLinearMap, ?_⟩
  rintro r ⟨μ, hμ, rfl⟩
  exact norm_eigenvalue_le_radius A.toContinuousLinearMap hμ

/-- The spectral radius is at most the numerical radius. -/
theorem eigenvalueRadius_le_radius (A : H →ₗ[ℂ] H) :
    eigenvalueRadius A ≤ radius A.toContinuousLinearMap := by
  refine Real.sSup_le ?_ (nonneg _)
  rintro r ⟨μ, hμ, rfl⟩
  exact norm_eigenvalue_le_radius A.toContinuousLinearMap hμ

/-- Every eigenvalue modulus is at most the eigenvalue spectral radius. -/
theorem norm_eigenvalue_le_eigenvalueRadius (A : H →ₗ[ℂ] H) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue A μ) : ‖μ‖ ≤ eigenvalueRadius A :=
  le_csSup (eigenvalue_moduli_bddAbove A) ⟨μ, hμ, rfl⟩

/-- In a nontrivial finite-dimensional complex space the radius is attained. -/
theorem eigenvalueRadius_mem [Nontrivial H] (A : H →ₗ[ℂ] H) :
    ∃ μ : ℂ, Module.End.HasEigenvalue A μ ∧ eigenvalueRadius A = ‖μ‖ := by
  have hfinite : Set.Finite {r : ℝ | ∃ μ : ℂ, Module.End.HasEigenvalue A μ ∧ r = ‖μ‖} := by
    refine ((Module.End.finite_hasEigenvalue A).image norm).subset ?_
    rintro r ⟨μ, hμ, rfl⟩
    exact ⟨μ, hμ, rfl⟩
  have hnonempty : Set.Nonempty {r : ℝ | ∃ μ : ℂ, Module.End.HasEigenvalue A μ ∧ r = ‖μ‖} := by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
    exact ⟨‖μ‖, μ, hμ, rfl⟩
  exact hnonempty.csSup_mem hfinite

/-- Passing to the continuous realization is an algebra equivalence. -/
noncomputable def continuousAlgEquiv : (H →ₗ[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H) :=
  AlgEquiv.ofLinearEquiv LinearMap.toContinuousLinearMap rfl (fun _ _ => rfl)

/-- The continuous operator spectrum is precisely the set of eigenvalues. -/
theorem mem_spectrum_iff_hasEigenvalue (A : H →ₗ[ℂ] H) (μ : ℂ) :
    μ ∈ spectrum ℂ A.toContinuousLinearMap ↔ Module.End.HasEigenvalue A μ := by
  change μ ∈ spectrum ℂ (continuousAlgEquiv (H := H) A) ↔ _
  rw [AlgEquiv.spectrum_eq (continuousAlgEquiv (H := H)) A]
  exact Module.End.hasEigenvalue_iff_mem_spectrum.symm

/-- A normal finite-dimensional operator has spectral radius equal to its norm. -/
theorem eigenvalueRadius_eq_opNorm_of_normal (A : H →ₗ[ℂ] H)
    (hA : A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A) :
    eigenvalueRadius A = ‖A.toContinuousLinearMap‖ := by
  let T := A.toContinuousLinearMap
  let : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hN : IsStarNormal T := by
    constructor
    ext x
    have hh := LinearMap.congr_fun hA x
    simpa [T, ContinuousLinearMap.star_eq_adjoint,
      ← LinearMap.adjoint_toContinuousLinearMap, LinearMap.comp_apply] using hh.symm
  let : IsStarNormal T := hN
  refine le_antisymm ((eigenvalueRadius_le_radius A).trans (radius_le_opNorm T)) ?_
  rcases subsingleton_or_nontrivial H with hs | hn
  · have hz : T = 0 := Subsingleton.elim _ _
    simpa [T, hz] using eigenvalueRadius_nonneg A
  · obtain ⟨μ, hμ, hnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
    rw [IsStarNormal.spectralRadius_eq_nnNorm T] at hnorm
    have heq : ‖μ‖ = ‖T‖ :=
      congrArg (fun r : NNReal => (r : ℝ)) (ENNReal.coe_inj.mp hnorm)
    rw [← heq]
    exact norm_eigenvalue_le_eigenvalueRadius A ((mem_spectrum_iff_hasEigenvalue A μ).mp hμ)

/-- Normal operators have numerical radius equal to their operator norm. -/
theorem radius_eq_opNorm_of_normal (A : H →ₗ[ℂ] H)
    (hA : A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A) :
    radius A.toContinuousLinearMap = ‖A.toContinuousLinearMap‖ := by
  apply le_antisymm (radius_le_opNorm _)
  rw [← eigenvalueRadius_eq_opNorm_of_normal A hA]
  exact eigenvalueRadius_le_radius A

end NumStability.OperatorNumericalRadius
