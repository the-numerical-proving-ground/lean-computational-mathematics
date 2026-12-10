import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# Real symmetric spectral sums

Finite orthonormal spectral sums are independent of the chosen eigenbasis, agree
with real continuous functional calculus, respect polynomials, and characterize
positive semidefiniteness through nonnegative eigenvalues. Scalar functions need
no regularity because their restrictions to a finite spectrum are continuous.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace NumStability.HDP.Matrix.RealSpectral
open scoped Matrix.Norms.L2Operator

/-- The canonical Hermitian spectral decomposition satisfies the coordinate equations. -/
theorem native_rawSpectralData {n : ℕ} {X : RealMatrix n} (hX : X.IsHermitian) :
    RawSpectralData X hX.eigenvalues (hX.eigenvectorUnitary : RealMatrix n) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro r s
    simpa using (hX.apply s r)
  · intro i j
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using
      congrArg (fun Z : RealMatrix n => Z i j) (Unitary.coe_star_mul_self hX.eigenvectorUnitary)
  · intro r s
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using
      congrArg (fun Z : RealMatrix n => Z r s) (Unitary.coe_mul_star_self hX.eigenvectorUnitary)
  · intro r s
    have h := congrArg (fun Z : RealMatrix n => Z r s) hX.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply,Matrix.mul_apply,Matrix.diagonal_apply,
      Matrix.star_apply,Function.comp_def,mul_assoc,mul_comm,mul_left_comm] using h
  · intro r i
    simpa [Matrix.mulVec,smul_eq_mul] using!
      congrFun (hX.mulVec_eigenvectorBasis i) r

/-- Real functional calculus is the canonical finite spectral sum, for arbitrary scalar functions. -/
theorem native_cfc_eq_rawSpectralSum {n : ℕ} {X : RealMatrix n} (hX : X.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f X = RawSpectralSum f hX.eigenvalues (hX.eigenvectorUnitary : RealMatrix n) := by
  rw [hX.cfc_eq]
  ext r s
  simp [Matrix.IsHermitian.cfc,RawSpectralSum,Unitary.conjStarAlgAut_apply,
    Matrix.mul_apply,Matrix.diagonal_apply,Matrix.star_apply,Function.comp_def,
    mul_assoc,mul_comm]

end NumStability.HDP.Matrix.RealSpectral

namespace NumStability.HDP.Matrix.RealSpectral
open scoped MatrixOrder

/-- The coordinate symmetry/quadratic-form predicate is ordinary matrix positive semidefiniteness. -/
theorem rawPSD_iff_posSemidef {n : ℕ} (X : RealMatrix n) :
    RawPSD X ↔ X.PosSemidef := by
  constructor
  · rintro ⟨hs,hq⟩
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext_iff.mpr
      intro i j
      simpa using hs j i
    · intro v
      simpa [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc] using hq v
  · intro h
    refine ⟨?_,?_⟩
    · intro i j
      simpa using h.isHermitian.apply j i
    · intro v
      simpa [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc] using
        h.dotProduct_mulVec_nonneg v

/-- Coordinate difference order agrees with the native positive semidefinite matrix order. -/
theorem rawLE_iff_nativeLE {n : ℕ} (X Y : RealMatrix n) : RawLE X Y ↔ X ≤ Y := by
  rw [RawLE,rawPSD_iff_posSemidef,← Matrix.nonneg_iff_posSemidef]
  exact sub_nonneg

/-- Native real functional calculus realizes the spectral-image relation. -/
theorem native_spectralImage {n : ℕ} {X : RealMatrix n} (hX : X.IsHermitian)
    (f : ℝ → ℝ) : RawSpectralImage X f (cfc f X) :=
  ⟨hX.eigenvalues, (hX.eigenvectorUnitary : RealMatrix n),
    native_rawSpectralData hX,native_cfc_eq_rawSpectralSum hX f⟩
end NumStability.HDP.Matrix.RealSpectral

namespace NumStability.HDP.Matrix.RealSpectral
open scoped Matrix.Norms.L2Operator

/-- The columns of valid spectral data form an orthonormal basis. -/
lemma raw_columns_star_mul_self {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData X lam U) :
    star U * U = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h.2.1 i j

/-- Completeness gives the corresponding row orthogonality identity. -/
lemma raw_rows_mul_star_self {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData X lam U) :
    U * star U = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h.2.2.1 i j

/-- The finite spectral sum is orthogonal conjugation of the diagonal scalar values. -/
lemma raw_sum_eq_conjugate {n : ℕ} (f : ℝ → ℝ)
    (lam : Fin n → ℝ) (U : RealMatrix n) :
    RawSpectralSum f lam U =
      U * Matrix.diagonal (fun i => f (lam i)) * star U := by
  ext r s
  simp [RawSpectralSum, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.star_apply, mul_comm, mul_left_comm]

/-- Valid spectral data reconstruct the original matrix by orthogonal conjugation. -/
lemma raw_reconstruct_as_conjugate {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData X lam U) :
    U * Matrix.diagonal lam * star U = X := by
  calc
    U * Matrix.diagonal lam * star U = RawSpectralSum id lam U :=
      (raw_sum_eq_conjugate id lam U).symm
    _ = X := by
      ext r s
      exact (h.2.2.2.1 r s).symm

/-- An intertwiner between two real diagonal matrices also intertwines every
real scalar function of their diagonals. Unequal eigenvalues force the overlap
entry to vanish; equal eigenvalues give equal scalar-function values. -/
lemma diagonal_intertwiner_function {n : ℕ} (lam mu : Fin n → ℝ)
    (C : RealMatrix n)
    (hC : Matrix.diagonal lam * C = C * Matrix.diagonal mu)
    (f : ℝ → ℝ) :
    Matrix.diagonal (fun i => f (lam i)) * C =
      C * Matrix.diagonal (fun j => f (mu j)) := by
  ext i j
  have hij := congrArg (fun Z : RealMatrix n => Z i j) hC
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
  by_cases heq : lam i = mu j
  · rw [heq, mul_comm]
  · have hz : C i j = 0 := by
      apply (mul_eq_mul_right_iff.mp ?_).resolve_left heq
      simpa only [mul_comm] using hij
    simp [hz]

/-- The defining spectral sum is independent of every valid real orthonormal
spectral decomposition, with no regularity condition on the scalar function. -/
theorem raw_spectralSum_basis_independent {n : ℕ} {X : RealMatrix n}
    {lam mu : Fin n → ℝ} {U V : RealMatrix n}
    (hU : RawSpectralData X lam U) (hV : RawSpectralData X mu V)
    (f : ℝ → ℝ) :
    RawSpectralSum f lam U = RawSpectralSum f mu V := by
  have hUU : star U * U = 1 := raw_columns_star_mul_self hU
  have hUU' : U * star U = 1 := raw_rows_mul_star_self hU
  have hVV : star V * V = 1 := raw_columns_star_mul_self hV
  have hVV' : V * star V = 1 := raw_rows_mul_star_self hV
  have hX : U * Matrix.diagonal lam * star U =
      V * Matrix.diagonal mu * star V :=
    (raw_reconstruct_as_conjugate hU).trans (raw_reconstruct_as_conjugate hV).symm
  let C : RealMatrix n := star U * V
  have hC : Matrix.diagonal lam * C = C * Matrix.diagonal mu := by
    calc
      Matrix.diagonal lam * C =
          (star U * U) * Matrix.diagonal lam * C := by rw [hUU, one_mul]
      _ = star U * (U * Matrix.diagonal lam * star U) * V := by
        dsimp only [C]
        noncomm_ring
      _ = star U * (V * Matrix.diagonal mu * star V) * V := by rw [hX]
      _ = C * Matrix.diagonal mu * (star V * V) := by
        dsimp only [C]
        noncomm_ring
      _ = C * Matrix.diagonal mu := by rw [hVV, mul_one]
  have hfC := diagonal_intertwiner_function lam mu C hC f
  rw [raw_sum_eq_conjugate f lam U, raw_sum_eq_conjugate f mu V]
  calc
    U * Matrix.diagonal (fun i => f (lam i)) * star U =
        U * (Matrix.diagonal (fun i => f (lam i)) * C) * star V := by
      dsimp only [C]
      calc
        U * Matrix.diagonal (fun i => f (lam i)) * star U =
            (U * Matrix.diagonal (fun i => f (lam i)) * star U) *
              (V * star V) := by rw [hVV', mul_one]
        _ = U * (Matrix.diagonal (fun i => f (lam i)) * (star U * V)) *
              star V := by noncomm_ring
    _ = U * (C * Matrix.diagonal (fun j => f (mu j))) * star V := by rw [hfC]
    _ = (U * star U) *
        (V * Matrix.diagonal (fun j => f (mu j)) * star V) := by
      dsimp only [C]
      noncomm_ring
    _ = V * Matrix.diagonal (fun j => f (mu j)) * star V := by rw [hUU', one_mul]

/-- Real CFC agrees with the spectral sum for every valid orthonormal
decomposition, by comparison with the canonical spectral basis. -/
theorem native_cfc_eq_rawSpectralSum_of_data {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n}
    (h : RawSpectralData X lam U) (f : ℝ → ℝ) :
    cfc f X = RawSpectralSum f lam U := by
  have hX : X.IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    simpa using h.1 j i
  exact (native_cfc_eq_rawSpectralSum hX f).trans
    (raw_spectralSum_basis_independent (native_rawSpectralData hX) h f)

end NumStability.HDP.Matrix.RealSpectral

namespace NumStability.HDP.Matrix.RealSpectral
/-- Every symmetric real matrix has a unique spectral image for every scalar function. -/
theorem existsUnique_spectralImage (n : ℕ) (X : RealMatrix n) (f : ℝ → ℝ) :
    RawSymmetric X → ∃! Y : RealMatrix n, RawSpectralImage X f Y := by
  intro hs
  have hX : X.IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    simpa using hs j i
  refine ⟨cfc f X, native_spectralImage hX f, ?_⟩
  intro Y hY
  rcases hY with ⟨lam, U, hdata, hY⟩
  exact hY.trans (native_cfc_eq_rawSpectralSum_of_data hdata f).symm

end NumStability.HDP.Matrix.RealSpectral
namespace NumStability.HDP.Matrix.RealSpectral

/-- The symmetry component of valid spectral data gives Hermitian symmetry. -/
lemma raw_data_isHermitian {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData X lam U) : X.IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  simpa using h.1 j i

/-- Spectral polynomial evaluation equals the ordinary finite matrix polynomial, including k=0. -/
theorem spectralSum_polynomial :
  ∀ (n p : ℕ) (a : Fin (p + 1) → ℝ) (X : RealMatrix n)
      (lam : Fin n → ℝ) (U : RealMatrix n),
    RawSpectralData X lam U →
      RawSpectralSum (fun x => ∑ k : Fin (p + 1), a k * x ^ k.val) lam U =
        ∑ k : Fin (p + 1), a k • X ^ k.val := by
  intro n p a X lam U h
  rw [← native_cfc_eq_rawSpectralSum_of_data h]
  have hx := raw_data_isHermitian h
  have heq : (fun x : ℝ => ∑ k : Fin (p+1), a k * x^k.val) =
      ∑ k : Fin (p+1), (fun x : ℝ => a k * x^k.val) := by
    funext x
    simp
  rw [heq,cfc_sum_univ (fun k : Fin (p+1) => fun x : ℝ => a k * x^k.val) X]
  apply Finset.sum_congr rfl
  intro k _
  rw [cfc_const_mul (a k) (fun x : ℝ => x^k.val) X]
  have hh : cfc (fun x : ℝ => x^k.val) X = X^k.val := cfc_pow_id X k.val hx
  exact congrArg (fun Y : RealMatrix n => a k • Y) hh
end NumStability.HDP.Matrix.RealSpectral

namespace NumStability.HDP.Matrix.RealSpectral

/-- Conjugating by the supplied orthonormal eigenbasis gives the listed diagonal. -/
lemma raw_diagonalize {n : ℕ} {X : RealMatrix n} {lam : Fin n → ℝ}
    {U : RealMatrix n} (h : RawSpectralData X lam U) :
    star U * X * U = Matrix.diagonal lam := by
  calc
    star U * X * U = star U * (U * Matrix.diagonal lam * star U) * U := by
      rw [raw_reconstruct_as_conjugate h]
    _ = (star U * U) * Matrix.diagonal lam * (star U * U) := by noncomm_ring
    _ = Matrix.diagonal lam := by simp [raw_columns_star_mul_self h]

/-- The quadratic-form predicate holds exactly when every listed eigenvalue is nonnegative. -/
theorem rawPSD_iff_eigenvalues_nonnegative :
  ∀ (n : ℕ) (X : RealMatrix n) (lam : Fin n → ℝ) (U : RealMatrix n),
    RawSpectralData X lam U → (RawPSD X ↔ ∀ i, 0 ≤ lam i) := by
  intro n X lam U h
  rw [rawPSD_iff_posSemidef]
  constructor
  · intro hx
    have hd : (star U * X * U).PosSemidef := by
      simpa only [Matrix.star_eq_conjTranspose] using hx.conjTranspose_mul_mul_same U
    rw [raw_diagonalize h] at hd
    exact Matrix.posSemidef_diagonal_iff.mp hd
  · intro hlam
    have hd : (Matrix.diagonal lam).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hlam
    have hx : (U * Matrix.diagonal lam * star U).PosSemidef := by
      simpa only [Matrix.star_eq_conjTranspose] using hd.mul_mul_conjTranspose_same U
    rwa [raw_reconstruct_as_conjugate h] at hx
end NumStability.HDP.Matrix.RealSpectral
