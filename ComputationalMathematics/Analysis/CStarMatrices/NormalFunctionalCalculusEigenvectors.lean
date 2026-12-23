/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.CStarMatrices.NormalCFC
import ComputationalMathematics.Analysis.LinearOperators.Schur.Complex.NormalTriangular.Diagonal
import ComputationalMathematics.Analysis.LinearOperators.Schur.Complex.Triangulation
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Spectral action of normal matrix functional calculus

The actual named normal matrix calculus acts on every supplied unitary spectral
representation by applying an arbitrary complex function to its diagonal.
All finite sizes, including the empty index type, retain the same formula.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
namespace Matrix
/-- The operator norm gives complex square matrices their C⋆-algebra structure. -/
local instance localCStarAlgebraFinComplex (n : ℕ) : CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) := l2OpCStarAlgebra (Fin n)
local instance (n : ℕ) : ContinuousFunctionalCalculus ℂ (Matrix (Fin n) (Fin n) ℂ) IsStarNormal :=
  normalContinuousFunctionalCalculus (Fin n)
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

/-- The named matrix calculus applies every complex function entrywise to a diagonal matrix. -/
theorem normalCFC_diagonal (n : ℕ) (lam : Fin n → ℂ) (f : ℂ → ℂ) :
    normalCFC f (Matrix.diagonal lam) =
      Matrix.diagonal (fun i => f (lam i)) := by
  classical
  change cfc (p := IsStarNormal) f (Matrix.diagonal lam) = _
  let φ : (Fin n → ℂ) →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { Matrix.diagonalAlgHom ℂ with
      map_star' := fun x => (Matrix.diagonal_conjTranspose x).symm }
  have hnormal : IsStarNormal (Matrix.diagonal lam) :=
    IsStarNormal.map φ lam
  have hc : ContinuousOn f (spectrum ℂ lam) := by
    rw [Pi.spectrum_eq]
    apply Set.Finite.continuousOn
    have hs (z : ℂ) : spectrum ℂ z = {z} := by
      simpa using (CFC.spectrum_algebraMap_eq (R := ℂ) (A := ℂ) z)
    simpa only [hs, Set.iUnion_singleton_eq_range] using Set.finite_range lam
  have hmap := φ.map_cfc f lam hc
    φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
    (inferInstance : IsStarNormal lam) hnormal
  have hpi : cfc (p := IsStarNormal) f lam = fun i => f (lam i) := by
    rw [cfc_map_pi (S := ℂ) f lam (by simpa only [← Pi.spectrum_eq] using hc)]
    funext i
    simpa using (cfc_algebraMap (A := ℂ) (lam i) f)
  rw [hpi] at hmap
  exact hmap.symm

/-- Every supplied unitary spectral representation gives the same actual named calculus. -/
theorem normalCFC_unitary_diagonal (n : ℕ) (f : ℂ → ℂ)
    (Q : Matrix.unitaryGroup (Fin n) ℂ) (lam : Fin n → ℂ) :
    normalCFC f
        ((Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam *
          (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      (Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => f (lam i)) *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  change cfc (p := IsStarNormal) f _ = _
  let ψ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) Q).toStarAlgHom
  have hd : IsStarNormal (Matrix.diagonal lam) := by
    constructor
    change (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam =
      Matrix.diagonal lam * (Matrix.diagonal lam)ᴴ
    simp [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, mul_comm]
  have hf := (Matrix.finite_spectrum (Matrix.diagonal lam)).continuousOn f
  have h := ψ.map_cfc f (Matrix.diagonal lam) hf
    ψ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hd
    (IsStarNormal.map ψ _)
  have hdia : cfc (p := IsStarNormal) f (Matrix.diagonal lam) =
      Matrix.diagonal (fun i => f (lam i)) := normalCFC_diagonal n lam f
  simpa only [hdia, ψ, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose] using! h.symm


private theorem diagonal_function_mulVec {n : ℕ} (lam : Fin n → ℂ) (f : ℂ → ℂ)
    (mu : ℂ) (x : Fin n → ℂ) (hx : diagonal lam *ᵥ x = mu • x) :
    diagonal (fun i => f (lam i)) *ᵥ x = f mu • x := by
  ext i
  have hi := congrFun hx i
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
  by_cases hxi : x i = 0
  · simp [hxi]
  · have hli : lam i = mu := (mul_right_cancel₀ hxi) hi
    rw [hli]

private theorem normal_diagonal_representation {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsStarNormal M) :
    ∃ (Q : Matrix.unitaryGroup (Fin n) ℂ) (lam : Fin n → ℂ),
      M = (Q : Matrix (Fin n) (Fin n) ℂ) * diagonal lam *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  obtain ⟨U, T, hU, hT, htri⟩ := NumStability.schur_triangulation M
  let Q : Matrix.unitaryGroup (Fin n) ℂ := ⟨U, hU⟩
  let : IsStarNormal M := hM
  have hnT : IsStarNormal T := by
    have hn := IsStarNormal.map (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) Q⁻¹) M
    simp only [Unitary.conjStarAlgAut_apply, Matrix.UnitaryGroup.inv_val,
      star_eq_conjTranspose, conjTranspose_conjTranspose] at hn
    change IsStarNormal (Uᴴ * M * U) at hn
    rwa [hT] at hn
  have hd := NumStability.normal_upperTriangular_isDiag htri
    (by simpa only [star_eq_conjTranspose] using hnT.star_comm_self.eq)
  have hdiag : T = diagonal (fun i => T i i) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, hd i j hij]
  refine ⟨Q, fun i => T i i, ?_⟩
  change M = U * diagonal (fun i => T i i) * Uᴴ
  rw [← hdiag, ← hT]
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  calc
    M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hUU]; simp
    _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [mul_assoc]

/-- The actual normal calculus acts by f(mu) on every mu-eigenvector, including zero.
No continuity, nonzero-vector or nonempty-dimension hypothesis is imposed. -/
theorem normalCFC_mulVec_of_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsStarNormal M) (f : ℂ → ℂ) (mu : ℂ) (x : Fin n → ℂ)
    (hx : M *ᵥ x = mu • x) :
    normalCFC f M *ᵥ x = f mu • x := by
  obtain ⟨Q, lam, hQ⟩ := normal_diagonal_representation M hM
  have hstar : (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Q.property
  have hunit : (Q : Matrix (Fin n) (Fin n) ℂ) * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Q.property
  let y := (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ x
  have hy : diagonal lam *ᵥ y = mu • y := by
    have h := congrArg (fun v => (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v) hx
    rw [hQ] at h
    have h' : (diagonal lam * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) *ᵥ x =
        mu • ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ x) := by
      simpa only [mulVec_mulVec, ← mul_assoc, hstar, one_mul, mulVec_smul] using h
    simpa only [← mulVec_mulVec] using h'
  have hfy := diagonal_function_mulVec lam f mu y hy
  have hrecover : (Q : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = x := by
    dsimp only [y]
    rw [mulVec_mulVec, hunit, one_mulVec]
  rw [hQ, normalCFC_unitary_diagonal]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  change (Q : Matrix (Fin n) (Fin n) ℂ) *ᵥ (diagonal (fun i => f (lam i)) *ᵥ y) = _
  rw [hfy, mulVec_smul, hrecover]

/-- The all-eigenvector scalar action uniquely determines the actual matrix calculus. -/
theorem eq_normalCFC_of_eigenvector_action {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) ℂ) (hM : IsStarNormal M) (f : ℂ → ℂ)
    (hN : ∀ (mu : ℂ) (x : Fin n → ℂ), M *ᵥ x = mu • x → N *ᵥ x = f mu • x) :
    N = normalCFC f M := by
  obtain ⟨Q, lam, hQ⟩ := normal_diagonal_representation M hM
  have hstar : (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Q.property
  have hunit : (Q : Matrix (Fin n) (Fin n) ℂ) * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Q.property
  have hMQ : M * Q = (Q : Matrix (Fin n) (Fin n) ℂ) * diagonal lam := by
    rw [hQ]
    simp only [mul_assoc, hstar, mul_one]
  have hcol (j : Fin n) : M *ᵥ (Q : Matrix (Fin n) (Fin n) ℂ).col j =
      lam j • (Q : Matrix (Fin n) (Fin n) ℂ).col j := by
    have h := congrArg (fun R : Matrix (Fin n) (Fin n) ℂ => R *ᵥ Pi.single j 1) hMQ
    rw [← mulVec_mulVec, ← mulVec_mulVec] at h
    rw [mulVec_single_one, diagonal_mulVec_single, mul_one] at h
    rw [mulVec_single] at h
    ext i
    have hi := congrFun h i
    change (M *ᵥ (Q : Matrix (Fin n) (Fin n) ℂ).col j) i = Q i j * lam j at hi
    change (M *ᵥ (Q : Matrix (Fin n) (Fin n) ℂ).col j) i = lam j * Q i j
    exact hi.trans (mul_comm _ _)
  have hNQ : N * Q = normalCFC f M * Q := by
    ext i j
    have he := (hN (lam j) _ (hcol j)).trans
      (normalCFC_mulVec_of_eigenvector M hM f (lam j) _ (hcol j)).symm
    exact congrFun he i
  calc
    N = (N * Q) * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [mul_assoc, hunit, mul_one]
    _ = (normalCFC f M * Q) * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [hNQ]
    _ = normalCFC f M := by rw [mul_assoc, hunit, mul_one]

/-- The same eigenvector action on the actual Euclidean continuous linear operator. -/
theorem normalCFC_toEuclideanCLM_of_eigenvector {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsStarNormal M) (f : ℂ → ℂ)
    (mu : ℂ) (x : EuclideanSpace ℂ (Fin n))
    (hx : toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M x = mu • x) :
    toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (normalCFC f M) x = f mu • x := by
  have hxraw : M *ᵥ WithLp.ofLp x = mu • WithLp.ofLp x := by
    have h := congrArg WithLp.ofLp hx
    simpa only [toEuclideanCLM_apply_eq_mulVec, WithLp.ofLp_toLp, WithLp.ofLp_smul] using h
  simpa only [toEuclideanCLM_apply_eq_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp] using
    congrArg (WithLp.toLp 2) (normalCFC_mulVec_of_eigenvector M hM f mu (WithLp.ofLp x) hxraw)

end Matrix
