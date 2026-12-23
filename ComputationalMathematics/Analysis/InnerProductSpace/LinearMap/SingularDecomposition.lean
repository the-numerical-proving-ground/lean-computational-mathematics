/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.Polar
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.Roots

/-!
# Complete singular decompositions and intrinsic multiplicities

A nonnegative diagonal action between two complete orthonormal bases determines the actual positive absolute value and its full singular-value multiset. Every finite-dimensional complex operator admits such bases, including singular operators and the zero-dimensional space. Characteristic-polynomial roots retain every repeated and zero diagonal value without imposing an order on the supplied index type.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexOrder
open Module
namespace NumStability
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [Fintype ι] [DecidableEq ι]

/-- Complete orthonormal singular bases can be stated by their full vector action. -/
theorem exists_orthonormalBases_apply_eq_singularValue (A : H →ₗ[ℂ] H) :
    ∃ q w : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H,
      ∀ j, A (q j) = (linearMapSingularValue A j : ℂ) • w j := by
  classical
  obtain ⟨q,w,h⟩ := exists_orthonormalBases_inner_eq_singularValue A
  refine ⟨q,w,fun j => w.repr.injective ?_⟩
  ext i
  simp only [w.repr_apply_apply, inner_smul_right, h i j,
    orthonormal_iff_ite.mp w.orthonormal i j]
  split_ifs <;> simp

/-- Any full nonnegative singular decomposition diagonalizes the intrinsic absolute value. -/
theorem linearMapAbs_apply_of_singular_bases (A : H →ₗ[ℂ] H)
    (q w : OrthonormalBasis ι ℂ H) (s : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hA : ∀ j, A (q j) = (s j : ℂ) • w j) (j : ι) :
    linearMapAbs A (q j) = (s j : ℂ) • q j := by
  classical
  let e := q.equiv w (Equiv.refl _)
  let U : H →ₗ[ℂ] H := e.toLinearMap
  let P : H →ₗ[ℂ] H := e.symm.toLinearMap.comp A
  have hU : U ∈ unitary (H →ₗ[ℂ] H) := linearIsometryEquiv_mem_unitary e
  have hPj (i : ι) : P (q i) = (s i : ℂ) • q i := by
    change e.symm (A (q i)) = _
    rw [hA i, map_smul]
    congr 1
    exact e.injective (by simp [e,OrthonormalBasis.equiv_apply_basis])
  have hmat : LinearMap.toMatrix q.toBasis q.toBasis P =
      Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext i l
    rw [LinearMap.toMatrix_apply, q.coe_toBasis_repr_apply, q.repr_apply_apply]
    change inner ℂ (q i) (P (q l)) = _
    rw [hPj l,inner_smul_right,orthonormal_iff_ite.mp q.orthonormal i l]
    by_cases hi : i = l <;> simp [hi]
  have hP : P.IsPositive := by
    apply (LinearMap.posSemidef_toMatrix_iff q).mp
    rw [hmat]
    exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hs i)
  have hfactor : A = U.comp P := by
    ext x
    exact (e.apply_symm_apply (A x)).symm
  have hPabs : P = linearMapAbs A :=
    (positive_polar_factor_eq_positiveSquareRoot A U P hU hP hfactor).trans
      (positiveSquareRoot_adjoint_comp_self A)
  rw [←hPabs]
  exact hPj j

/-- A complete eigenbasis determines all characteristic roots with their multiplicities. -/
theorem charpoly_roots_eq_basis_values {V κ : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype κ] [DecidableEq κ]
    (T : V →ₗ[ℂ] V) (b : Basis κ ℂ V)
    (d : κ → ℂ) (h : ∀ j, T (b j) = d j • b j) :
    T.charpoly.roots = Finset.univ.val.map d := by
  classical
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply,h j]
    by_cases hi : i = j <;> simp [hi]
  rw [←LinearMap.charpoly_toMatrix T b,hmat,Matrix.charpoly_diagonal,
    Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map] using!
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)

/-- Every full nonnegative singular decomposition gives the whole intrinsic singular multiset. -/
theorem singularValue_multiset_eq_of_singular_bases (A : H →ₗ[ℂ] H)
    (q w : OrthonormalBasis ι ℂ H) (s : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hA : ∀ j, A (q j) = (s j : ℂ) • w j) :
    Finset.univ.val.map (linearMapSingularValue A) = Finset.univ.val.map s := by
  classical
  let b := (linearMapAbs_isPositive A).isSymmetric.eigenvectorBasis rfl
  have hleft := charpoly_roots_eq_basis_values (linearMapAbs A) b.toBasis
    (fun j => (linearMapSingularValue A j : ℂ))
    (fun j => (linearMapAbs_isPositive A).isSymmetric.apply_eigenvectorBasis rfl j)
  have hright := charpoly_roots_eq_basis_values (linearMapAbs A) q.toBasis
    (fun j => (s j : ℂ)) (linearMapAbs_apply_of_singular_bases A q w s hs hA)
  have hc := hleft.symm.trans hright
  have hr := congrArg (Multiset.map Complex.re) hc
  simpa only [Multiset.map_map,Function.comp_def,Complex.ofReal_re] using hr

end NumStability
