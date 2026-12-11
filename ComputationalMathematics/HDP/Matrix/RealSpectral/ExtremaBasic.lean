import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaDefs
import ComputationalMathematics.HDP.Matrix.RealSpectral.FunctionalCalculus
import ComputationalMathematics.HDP.Matrix.RealSpectral.NormOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Attained extrema of real symmetric matrix spectra

The actual nonzero-vector eigenvalue set agrees with every valid orthonormal
spectral list. In positive dimension its supremum is attained, and the genuine
Euclidean operator norm is both the maximum absolute eigenvalue and the maximum
of the largest eigenvalues of the matrix and its negative.
-/
noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Matrix.RealSpectral

/-- Every real symmetric matrix admits complete orthonormal spectral data. -/
theorem exists_raw_data {n : ℕ} (A : RealMatrix n) (hA : RawSymmetric A) :
    ∃ (lam : Fin n → ℝ) (U : RealMatrix n), RawSpectralData A lam U := by
  have hherm : A.IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    simpa using hA j i
  exact ⟨hherm.eigenvalues, hherm.eigenvectorUnitary, native_rawSpectralData hherm⟩

/-- Actual nonzero-vector eigenvalues equal the range of every valid spectral list,
including the empty-dimensional case. -/
theorem raw_eigenvalue_set_eq_range {n : ℕ} {A : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData A lam U) :
    realEigenvalueSet A = Set.range lam := by
  classical
  ext z
  constructor
  · rintro ⟨v, hv, heig⟩
    have hvEigen : A.mulVec v = z • v := by
      funext i
      exact heig i
    let w : Fin n → ℝ := (star U).mulVec v
    have hUw : U.mulVec w = v := by
      change U.mulVec ((star U).mulVec v) = v
      rw [Matrix.mulVec_mulVec, raw_rows_mul_star_self h, Matrix.one_mulVec]
    have hw : w ≠ 0 := by
      intro hw0
      apply hv
      rw [← hUw, hw0, Matrix.mulVec_zero]
    have hdiag : (Matrix.diagonal lam).mulVec w = z • w := by
      calc
        _ = (star U * A * U).mulVec w := by rw [raw_diagonalize h]
        _ = (star U).mulVec (A.mulVec (U.mulVec w)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star U).mulVec (A.mulVec v) := by rw [hUw]
        _ = (star U).mulVec (z • v) := by rw [hvEigen]
        _ = z • w := by rw [Matrix.mulVec_smul]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hw (funext hh)
    have hprod : lam i * w i = z * w i := by
      simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun hdiag i
    exact ⟨i, mul_right_cancel₀ hi hprod⟩
  · rintro ⟨i, rfl⟩
    refine ⟨fun r => U r i, ?_, ?_⟩
    · intro hv
      have hz : ∀ r, U r i = 0 := fun r => congrFun hv r
      have hc := h.2.1 i i
      simp [hz] at hc
    · intro r
      exact h.2.2.2.2 r i

/-- Positive dimension makes the real spectrum finite, nonempty and bounded,
with an attained largest eigenvalue. -/
theorem raw_eigenvalue_set_properties {n : ℕ} (hn : 0 < n)
    (A : RealMatrix n) (hA : RawSymmetric A) :
    (realEigenvalueSet A).Nonempty ∧ (realEigenvalueSet A).Finite ∧
      BddAbove (realEigenvalueSet A) ∧
      largestEigenvalue A ∈ realEigenvalueSet A ∧
      ∀ z ∈ realEigenvalueSet A, z ≤ largestEigenvalue A := by
  obtain ⟨lam, U, h⟩ := exists_raw_data A hA
  have hrange := raw_eigenvalue_set_eq_range h
  have hfin : (realEigenvalueSet A).Finite := by
    rw [hrange]
    exact Set.finite_range lam
  have hne : (realEigenvalueSet A).Nonempty := by
    rw [hrange]
    exact ⟨lam ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩⟩
  exact ⟨hne, hfin, hfin.bddAbove, hne.csSup_mem hfin,
    fun z hz => le_csSup hfin.bddAbove hz⟩


/-- Every valid list computes the same real spectral supremum. -/
theorem largest_eigenvalue_eq_sup_range {n : ℕ} {A : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData A lam U) :
    largestEigenvalue A = sSup (Set.range lam) := by
  unfold largestEigenvalue
  rw [raw_eigenvalue_set_eq_range h]

/-- Every valid positive-dimensional list attains and is bounded by the largest
eigenvalue of the original matrix. -/
theorem raw_list_max_properties {n : ℕ} (hn : 0 < n) {A : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData A lam U) :
    (∃ i, lam i = largestEigenvalue A) ∧ ∀ i, lam i ≤ largestEigenvalue A := by
  have hp := raw_eigenvalue_set_properties hn A h.1
  constructor
  · have hm := hp.2.2.2.1
    rw [raw_eigenvalue_set_eq_range h] at hm
    exact hm
  · intro i
    exact hp.2.2.2.2 (lam i) (by rw [raw_eigenvalue_set_eq_range h]; exact ⟨i, rfl⟩)

/-- A constant spectral function gives the corresponding scalar identity matrix. -/
theorem raw_spectral_sum_constant {n : ℕ} {A : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData A lam U) (c : ℝ) :
    RawSpectralSum (fun _ => c) lam U = c • (1 : RealMatrix n) := by
  ext r s
  change (∑ i, c * U r i * U s i) = c * (if r = s then 1 else 0)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h.2.2.1 r s]

/-- The identity spectral function reconstructs the original matrix. -/
theorem raw_spectral_sum_identity {n : ℕ} {A : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData A lam U) :
    RawSpectralSum id lam U = A := by
  ext r s
  exact (h.2.2.2.1 r s).symm

/-- Negating the eigenvalues with the same orthonormal basis diagonalizes -A. -/
theorem raw_data_neg {n : ℕ} {A : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData A lam U) :
    RawSpectralData (-A) (fun i => -lam i) U := by
  refine ⟨?_, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro r s
    simpa only [Matrix.neg_apply] using congrArg Neg.neg (h.1 r s)
  · intro r s
    simpa only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] using
      congrArg Neg.neg (h.2.2.2.1 r s)
  · intro r i
    simpa only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] using
      congrArg Neg.neg (h.2.2.2.2 r i)

/-- The actual Euclidean operator norm is the maximum absolute eigenvalue
for every valid spectral list in positive dimension. -/
theorem euclidean_operator_norm_eq_sup_abs {n : ℕ} (hn : 0 < n)
    {A : RealMatrix n} {lam : Fin n → ℝ} {U : RealMatrix n}
    (h : RawSpectralData A lam U) :
    NumStability.realMatrixOperatorNorm A = sSup (Set.range (fun i => |lam i|)) := by
  have hfin : (Set.range (fun i => |lam i|)).Finite := Set.finite_range _
  have hne : (Set.range (fun i => |lam i|)).Nonempty :=
    ⟨|lam ⟨0, hn⟩|, ⟨⟨0, hn⟩, rfl⟩⟩
  let B : ℝ := sSup (Set.range (fun i => |lam i|))
  have hbound (i : Fin n) : |lam i| ≤ B := le_csSup hfin.bddAbove ⟨i, rfl⟩
  apply le_antisymm
  · apply (norm_le_iff_scalar_bounds hn A h.1 B).2
    have hlo := rawSpectralSum_le_of_pointwise (fun _ => -B) id lam U
      (fun i => (abs_le.mp (hbound i)).1)
    have hhi := rawSpectralSum_le_of_pointwise id (fun _ => B) lam U
      (fun i => (abs_le.mp (hbound i)).2)
    rw [raw_spectral_sum_constant h, raw_spectral_sum_identity h] at hlo
    rw [raw_spectral_sum_identity h, raw_spectral_sum_constant h] at hhi
    exact ⟨hlo, hhi⟩
  · apply csSup_le hne
    rintro z ⟨i, rfl⟩
    exact abs_eigenvalue_le_euclideanOperatorNorm h i

/-- The absolute spectral maximum is the maximum of the two largest eigenvalues
of A and -A, without any positivity assumption on A. -/
theorem sup_abs_eq_two_extrema {n : ℕ} (hn : 0 < n)
    {A : RealMatrix n} {lam : Fin n → ℝ} {U : RealMatrix n}
    (h : RawSpectralData A lam U) :
    sSup (Set.range (fun i => |lam i|)) =
      max (largestEigenvalue A) (largestEigenvalue (-A)) := by
  have hfin : (Set.range (fun i => |lam i|)).Finite := Set.finite_range _
  have hne : (Set.range (fun i => |lam i|)).Nonempty :=
    ⟨|lam ⟨0, hn⟩|, ⟨⟨0, hn⟩, rfl⟩⟩
  have hp := raw_list_max_properties hn h
  have hnprops := raw_list_max_properties hn (raw_data_neg h)
  apply le_antisymm
  · apply csSup_le hne
    rintro z ⟨i, rfl⟩
    apply abs_le.mpr
    constructor
    · have hi := (hnprops.2 i).trans (le_max_right (largestEigenvalue A) _)
      linarith
    · exact (hp.2 i).trans (le_max_left _ _)
  · apply max_le
    · obtain ⟨i, hi⟩ := hp.1
      calc
        largestEigenvalue A = lam i := hi.symm
        _ ≤ |lam i| := le_abs_self _
        _ ≤ _ := le_csSup hfin.bddAbove ⟨i, rfl⟩
    · obtain ⟨i, hi⟩ := hnprops.1
      calc
        largestEigenvalue (-A) = -lam i := hi.symm
        _ ≤ |lam i| := neg_le_abs _
        _ ≤ _ := le_csSup hfin.bddAbove ⟨i, rfl⟩

end NumStability.HDP.Matrix.RealSpectral
