/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.AdditiveMap
import ComputationalMathematics.Analysis.TensorProduct.FiniteDimension
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.ComplexEigenvalues
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Order.PiLex

/-!
# Eigenvalues of a positive-degree additive tensor map

The triangular characteristic polynomial computes the possible eigenvalue sums.
Its root computation is used in the proof of the forward implication.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace PiTensorProduct

local instance {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    {k : ℕ} : FiniteDimensional ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
  NumStability.finiteDimensional_piTensorProduct (fun _ : Fin k => H)

section TriangularBasis

variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
variable {k n : ℕ}

omit [FiniteDimensional ℂ H] in
private theorem additiveMap_basisEntry (A : H →ₗ[ℂ] H) (b : Module.Basis (Fin n) ℂ H)
    (p q : Fin k → Fin n) :
    let B := Basis.piTensorProduct (fun _ : Fin k => b)
    LinearMap.toMatrix B B (additiveMap (ι := Fin k) A) p q =
      ∑ j : Fin k, ∏ i : Fin k,
        b.repr (Function.update (fun l => b (q l)) j (A (b (q j))) i) (p i) := by
  classical
  dsimp only
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, additiveMap_tprod,
    map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun _ _ => Basis.piTensorProduct_repr_tprod_apply _ _ _

/-- The characteristic polynomial of the additive tensor map in any triangularizing
factor basis, indexed by all ordered tuples of factor diagonal entries. -/
private theorem additiveMap_charpoly_of_triangular_basis (A : H →ₗ[ℂ] H) (b : Module.Basis (Fin n) ℂ H)
    (hA : (LinearMap.toMatrix b b A).BlockTriangular id) :
    (additiveMap (ι := Fin k) A).charpoly =
      ∏ p : Fin k → Fin n, (Polynomial.X -
        Polynomial.C (∑ j : Fin k, LinearMap.toMatrix b b A (p j) (p j))) := by
  classical
  let B := Basis.piTensorProduct (fun _ : Fin k => b)
  let C := B.reindex (@toLex (Fin k → Fin n))
  let : Fintype (Lex (Fin k → Fin n)) := Fintype.ofEquiv _ toLex
  have hentry (p q : Lex (Fin k → Fin n)) :
      LinearMap.toMatrix C C (additiveMap (ι := Fin k) A) p q =
        LinearMap.toMatrix B B (additiveMap (ι := Fin k) A) (ofLex p) (ofLex q) := by
    simp only [LinearMap.toMatrix_apply, C, Module.Basis.repr_reindex_apply,
      Module.Basis.reindex_apply, toLex_symm_eq]
  have htri : (LinearMap.toMatrix C C (additiveMap (ι := Fin k) A)).BlockTriangular id := by
    intro p q hpq
    obtain ⟨i, _, hi⟩ : Pi.Lex (· < ·) (· < ·) (ofLex q) (ofLex p) := hpq
    rw [hentry, additiveMap_basisEntry]
    refine Finset.sum_eq_zero fun j _ => Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hij : i = j
    · subst j
      rw [Function.update_self]
      simpa only [LinearMap.toMatrix_apply] using hA hi
    · rw [Function.update_of_ne hij, b.repr_self, Finsupp.single_eq_of_ne (ne_of_gt hi)]
  have hdiag (p : Lex (Fin k → Fin n)) :
      LinearMap.toMatrix C C (additiveMap (ι := Fin k) A) p p =
        ∑ j : Fin k, LinearMap.toMatrix b b A (ofLex p j) (ofLex p j) := by
    rw [hentry, additiveMap_basisEntry]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.prod_eq_single j, Function.update_self, LinearMap.toMatrix_apply]
    intro i hi
    rw [Function.update_of_ne hi, b.repr_self, Finsupp.single_eq_same]
  rw [← LinearMap.charpoly_toMatrix (additiveMap (ι := Fin k) A) C,
    Matrix.charpoly_of_isUpperTriangular _ htri]
  exact Fintype.prod_equiv ofLex _ _ fun p => by rw [hdiag]

end TriangularBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {k : ℕ}

/-- The complete characteristic polynomial has one factor for every ordered
tuple from the full algebraic eigenvalue list of the original operator. -/
private theorem additiveMap_charpoly (A : H →ₗ[ℂ] H) :
    (additiveMap (ι := Fin k) A).charpoly =
      ∏ p : Fin k → Fin (Module.finrank ℂ H),
        (Polynomial.X - Polynomial.C (∑ j, NumStability.complexEigenvalues A (p j))) :=
  additiveMap_charpoly_of_triangular_basis A (NumStability.complexSchurBasis A).toBasis
    (NumStability.complexSchurBasis_triangular A)

/-- Every ordered tuple of factor eigenvalue indices contributes one occurrence,
including tuples with repeated indices and different tuples with the same sum. -/
private theorem additiveMap_charpoly_roots (A : H →ₗ[ℂ] H) :
    (additiveMap (ι := Fin k) A).charpoly.roots =
      Finset.univ.val.map
        (fun p : Fin k → Fin (Module.finrank ℂ H) => ∑ j, NumStability.complexEigenvalues A (p j)) := by
  rw [additiveMap_charpoly, Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map] using! Polynomial.roots_multiset_prod_X_sub_C
    (Finset.univ.val.map
      (fun p : Fin k → Fin (Module.finrank ℂ H) => ∑ j, NumStability.complexEigenvalues A (p j)))

/-- A scalar is an actual eigenvalue of the additive tensor map exactly when
it is a sum indexed by an ordered tuple of factor eigenvalues. -/
private theorem additiveMap_hasEigenvalue_iff (A : H →ₗ[ℂ] H) (z : ℂ) :
    Module.End.HasEigenvalue (additiveMap (ι := Fin k) A) z ↔
      ∃ p : Fin k → Fin (Module.finrank ℂ H), (∑ j, NumStability.complexEigenvalues A (p j)) = z := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← Polynomial.mem_roots ((LinearMap.charpoly_monic _).ne_zero), additiveMap_charpoly_roots]
  simp

/-- Every eigenvalue is a sum of factor eigenvalues over the tensor slots. -/
theorem additiveMap_eigenvalue_eq_sum (_hk : 0 < k) (A : H →ₗ[ℂ] H) (z : ℂ)
    (hz : Module.End.HasEigenvalue (additiveMap (ι := Fin k) A) z) :
    ∃ a : Fin k → ℂ, (∀ j, Module.End.HasEigenvalue A (a j)) ∧ z = ∑ j, a j := by
  have hindex (a : ℂ) :
      Module.End.HasEigenvalue A a ↔
        ∃ i, NumStability.complexEigenvalues A i = a := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
      ← Polynomial.mem_roots (LinearMap.charpoly_monic A).ne_zero,
      ← NumStability.complexEigenvalues_multiset]
    simp
  obtain ⟨p, hp⟩ := (additiveMap_hasEigenvalue_iff A z).mp hz
  exact ⟨fun j => NumStability.complexEigenvalues A (p j),
    fun j => (hindex _).mpr ⟨p j, rfl⟩, hp.symm⟩

end PiTensorProduct
