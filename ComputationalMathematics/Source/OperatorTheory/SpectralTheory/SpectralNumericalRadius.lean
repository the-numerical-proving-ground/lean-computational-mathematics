/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.SpectralNumericalRadiusSpec
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.SpectralRadius
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Spectral Numerical Radius -/

set_option autoImplicit false
universe u

open scoped Matrix Matrix.Norms.L2Operator

namespace NumStability.OperatorTheory

private lemma hasEigenvalue_iff_exists {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) (μ : ℂ) :
    Module.End.HasEigenvalue A μ ↔ ∃ v : H, v ≠ 0 ∧ A v = μ • v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, hv, hAv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv⟩

private lemma eigenvalueRadius_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) :
    OperatorNumericalRadius.eigenvalueRadius A = eigenvalueSpectralRadius A := by
  rfl

theorem spectralRadiusMaximum : Specifications.spectralRadiusMaximum.{u} := by
  intro H _ _ _ A
  refine ⟨?_, ?_, ?_⟩
  · intro μ hμ
    rw [← eigenvalueRadius_eq]
    exact OperatorNumericalRadius.norm_eigenvalue_le_eigenvalueRadius A
      ((hasEigenvalue_iff_exists A μ).mpr hμ)
  · rintro ⟨v, hv⟩
    let : Nontrivial H := ⟨⟨v, 0, hv⟩⟩
    obtain ⟨μ, hμ, hr⟩ := OperatorNumericalRadius.eigenvalueRadius_mem A
    exact ⟨μ, (hasEigenvalue_iff_exists A μ).mp hμ, by rwa [eigenvalueRadius_eq] at hr⟩
  · intro hzero
    have hempty : {r : ℝ | ∃ μ : ℂ, (∃ v : H, v ≠ 0 ∧ A v = μ • v) ∧ r = ‖μ‖} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨μ, ⟨v, hv, _⟩, _⟩
      exact hv (hzero v)
    unfold eigenvalueSpectralRadius OperatorNumericalRadius.eigenvalueRadius
    simp_rw [hasEigenvalue_iff_exists]
    rw [hempty, Real.sSup_empty]

end NumStability.OperatorTheory
