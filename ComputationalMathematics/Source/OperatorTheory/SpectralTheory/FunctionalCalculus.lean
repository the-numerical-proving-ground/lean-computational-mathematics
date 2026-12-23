/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.CStarMatrices.NormalFunctionalCalculusEigenvectors
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.FunctionalCalculusSpec
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.Spectral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Functional Calculus -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
universe u
namespace NumStability.OperatorTheory

/-- The operator norm gives complex square matrices their C⋆-algebra structure. -/
local instance localCStarAlgebraMatrixFinComplex (n : ℕ) : CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) where
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

private theorem diagonal_cfc (n : ℕ) (lam : Fin n → ℂ) (f : ℂ → ℂ) :
    cfc (p := IsStarNormal) f (Matrix.diagonal lam) =
      Matrix.diagonal (fun i => f (lam i)) := by
  exact Matrix.normalCFC_diagonal n lam f

private theorem spectral_cfc (n : ℕ) (f : ℂ → ℂ)
    (Q : Matrix.unitaryGroup (Fin n) ℂ) (lam : Fin n → ℂ) :
    cfc (p := IsStarNormal) f
        ((Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam *
          (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      (Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => f (lam i)) *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  exact Matrix.normalCFC_unitary_diagonal n f Q lam

theorem normalOperatorComplexFunctionalCalculus :
    Specifications.normalOperatorComplexFunctionalCalculus.{u} := by
  classical
  refine ⟨diagonal_cfc, ?_⟩
  intro H _ _ _ A
  dsimp only
  intro hA
  let n := Module.finrank ℂ H
  let E := stdOrthonormalBasis ℂ H
  let mat := LinearMap.toMatrix E.toBasis E.toBasis
  let lift := Matrix.toLin E.toBasis E.toBasis
  let M := mat A
  have : IsStarNormal A := hA
  have hM : IsStarNormal M := IsStarNormal.map (LinearMap.toMatrixOrthonormal E) A
  have hfinite := Matrix.finite_spectrum M
  refine ⟨hM, hfinite, ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    refine ⟨Matrix.toLin_toMatrix _ _ _, LinearMap.toMatrix_adjoint E E B, ?_, ?_⟩
    · intro i j
      exact LinearMap.toMatrixOrthonormal_apply_apply E B i j
    · intro C
      exact LinearMap.toMatrix_comp E.toBasis E.toBasis E.toBasis B C
  · intro N
    exact LinearMap.toMatrix_toLin _ _ _
  · intro b
    simpa only [LinearMap.toMatrix_id_eq_basis_toMatrix] using!
      E.toMatrix_orthonormalBasis_mem_unitary b
  · obtain ⟨_, lam, b, _, _, _, hb, _⟩ :=
      (spectralDecompositionWithMultiplicities H A hA E).2.2
    refine ⟨b, lam, ?_⟩
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (A (b j)) i = _
    rw [hb, map_smul]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  · intro f
    have hf : ContinuousOn f (spectrum ℂ M) := hfinite.continuousOn f
    refine ⟨hf, LinearMap.toMatrix_toLin _ _ _, ?_, ?_⟩
    · intro Q lam hQ
      change M = (Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ at hQ
      let ψ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) Q
      have hs : spectrum ℂ M = Set.range lam := by
        calc
          spectrum ℂ M = spectrum ℂ (ψ (Matrix.diagonal lam)) := by rw [hQ]; rfl
          _ = spectrum ℂ (Matrix.diagonal lam) := AlgEquiv.spectrum_eq ψ _
          _ = Set.range lam := spectrum_diagonal lam
      have hc : cfc (p := IsStarNormal) f M =
          (Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => f (lam i)) *
            (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [hQ]
        exact spectral_cfc n f Q lam
      exact ⟨hs, hc, congrArg lift hc⟩
    · intro b lam hb
      let F := (LinearMap.toMatrixOrthonormal E).symm.trans
        (LinearMap.toMatrixOrthonormal b)
      have hFb : F M = Matrix.diagonal lam := by
        change LinearMap.toMatrix b.toBasis b.toBasis (lift M) = _
        dsimp only [M, mat, lift]
        rw [Matrix.toLin_toMatrix]
        exact hb
      let Fhom : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ := F.toStarAlgHom
      have hm := Fhom.map_cfc f M hf
        Fhom.toAlgHom.toLinearMap.continuous_of_finiteDimensional hM
        (IsStarNormal.map F M)
      change F (cfc (p := IsStarNormal) f M) = cfc (p := IsStarNormal) f (F M) at hm
      have hdiag : LinearMap.toMatrix b.toBasis b.toBasis
          (lift (cfc (p := IsStarNormal) f M)) =
            Matrix.diagonal (fun i => f (lam i)) := by
        change F (cfc (p := IsStarNormal) f M) = _
        rw [hm, hFb, diagonal_cfc]
      refine ⟨hdiag, ?_⟩
      intro i
      calc
        lift (cfc (p := IsStarNormal) f M) (b i) =
            Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal (fun j => f (lam j)))
              (b.toBasis i) := by
          rw [← hdiag, Matrix.toLin_toMatrix]
          rfl
        _ = f (lam i) • b i := by
          rw [Matrix.toLin_self]
          simp [Matrix.diagonal_apply]

end NumStability.OperatorTheory
