import ComputationalMathematics.HDP.Matrix.RealSpectral.FunctionalCalculus
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Tactic

/-!
# Spectral order for arbitrary real scalar functions

Pointwise comparison on eigenvalues gives positive semidefinite order of the
spectral sums. Every eigenvalue is bounded by the Euclidean operator norm, so
comparison on a closed scalar interval transfers to every symmetric matrix
with that norm bound, independently of the chosen spectral decomposition.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Matrix.RealSpectral

/-- The spectral outer-product sum is symmetric, even before orthonormality
or spectral reconstruction is imposed. -/
lemma rawSpectralSum_symmetric {n : ℕ} (f : ℝ → ℝ)
    (lam : Fin n → ℝ) (U : RealMatrix n) :
    RawSymmetric (RawSpectralSum f lam U) := by
  intro r s
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The raw quadratic form is the sum of scalar spectral weights
times squared coordinates. -/
lemma rawSpectralSum_quadratic {n : ℕ} (f : ℝ → ℝ)
    (lam : Fin n → ℝ) (U : RealMatrix n) (v : Fin n → ℝ) :
    (∑ r : Fin n, ∑ s : Fin n, v r * RawSpectralSum f lam U r s * v s) =
      ∑ i : Fin n, f (lam i) * (∑ r : Fin n, U r i * v r) ^ 2 := by
  classical
  calc
    (∑ r : Fin n, ∑ s : Fin n, v r * RawSpectralSum f lam U r s * v s) =
        ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n,
          f (lam i) * (U r i * v r) * (U s i * v s) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      simp only [RawSpectralSum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ r : Fin n, ∑ i : Fin n, ∑ s : Fin n,
          f (lam i) * (U r i * v r) * (U s i * v s) := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          f (lam i) * (U r i * v r) * (U s i * v s) := Finset.sum_comm
    _ = ∑ i : Fin n, f (lam i) * (∑ r : Fin n, U r i * v r) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ r : Fin n, ∑ s : Fin n,
            f (lam i) * (U r i * v r) * (U s i * v s)) =
            ∑ r : Fin n, (f (lam i) * (U r i * v r)) *
              (∑ s : Fin n, U s i * v s) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
        _ = (∑ r : Fin n, f (lam i) * (U r i * v r)) *
            (∑ s : Fin n, U s i * v s) := by rw [Finset.sum_mul]
        _ = f (lam i) * (∑ r : Fin n, U r i * v r) ^ 2 := by
          rw [← Finset.mul_sum]
          ring

/-- Nonnegative scalar weights give the actual raw PSD quadratic form. -/
lemma rawPSD_spectralSum_of_nonneg {n : ℕ} (f : ℝ → ℝ)
    (lam : Fin n → ℝ) (U : RealMatrix n)
    (hf : ∀ i, 0 ≤ f (lam i)) : RawPSD (RawSpectralSum f lam U) := by
  refine ⟨rawSpectralSum_symmetric f lam U, ?_⟩
  intro v
  rw [rawSpectralSum_quadratic]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _)

/-- A pointwise inequality on the listed eigenvalues gives PSD spectral order.
The conclusion holds for arbitrary U, including every valid orthonormal
spectral decomposition. -/
theorem rawSpectralSum_le_of_pointwise {n : ℕ} (f g : ℝ → ℝ)
    (lam : Fin n → ℝ) (U : RealMatrix n)
    (hfg : ∀ i, f (lam i) ≤ g (lam i)) :
    RawLE (RawSpectralSum f lam U) (RawSpectralSum g lam U) := by
  have hdiff : RawSpectralSum g lam U - RawSpectralSum f lam U =
      RawSpectralSum (fun x => g x - f x) lam U := by
    ext r s
    simp only [Matrix.sub_apply, RawSpectralSum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change RawPSD (RawSpectralSum g lam U - RawSpectralSum f lam U)
  rw [hdiff]
  exact rawPSD_spectralSum_of_nonneg _ lam U (fun i => sub_nonneg.mpr (hfg i))

/-- Every valid listed eigenvalue is bounded by the genuine Euclidean
operator norm, by column normalization and the eigenvector equation. -/
theorem abs_eigenvalue_le_euclideanOperatorNorm {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n}
    (h : RawSpectralData X lam U) (i : Fin n) :
    |lam i| ≤ ‖NumStability.realMatrixContinuousLinearMap X‖ := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun r => U r i)
  have hsq : (∑ r : Fin n, (U r i) ^ 2) = 1 := by
    simpa only [pow_two, ite_eq_left rfl] using! h.2.1 i i
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ r : Fin n, ‖U r i‖ ^ 2) = 1
    simp only [Real.norm_eq_abs, sq_abs, hsq, Real.sqrt_one]
  have heig : NumStability.realMatrixContinuousLinearMap X v = lam i • v := by
    ext r
    change (∑ s : Fin n, X r s * U s i) = lam i * U r i
    exact h.2.2.2.2 r i
  have hb := ContinuousLinearMap.le_opNorm (NumStability.realMatrixContinuousLinearMap X) v
  rw [heig, norm_smul, Real.norm_eq_abs, hv, mul_one, mul_one] at hb
  exact hb

/-- The interval premise applies to every eigenvalue because its absolute
value is genuinely bounded by the same matrix norm and the same K. -/
theorem rawSpectralSum_le_of_interval {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData X lam U)
    (f g : ℝ → ℝ) (K : ℝ)
    (hfg : ∀ x : ℝ, |x| ≤ K → f x ≤ g x)
    (hX : ‖NumStability.realMatrixContinuousLinearMap X‖ ≤ K) :
    RawLE (RawSpectralSum f lam U) (RawSpectralSum g lam U) := by
  apply rawSpectralSum_le_of_pointwise
  intro i
  exact hfg (lam i) ((abs_eigenvalue_le_euclideanOperatorNorm h i).trans hX)

/-- Arbitrarily chosen valid spectral images satisfy PSD order.
Basis independence puts both images in a common spectral basis. -/
theorem rawSpectralImage_le_of_interval {n : ℕ} {X Yf Yg : RealMatrix n}
    (f g : ℝ → ℝ) (K : ℝ)
    (hfg : ∀ x : ℝ, |x| ≤ K → f x ≤ g x)
    (hX : ‖NumStability.realMatrixContinuousLinearMap X‖ ≤ K)
    (hYf : RawSpectralImage X f Yf) (hYg : RawSpectralImage X g Yg) :
    RawLE Yf Yg := by
  rcases hYf with ⟨lam, U, hU, rfl⟩
  rcases hYg with ⟨mu, V, hV, hYg⟩
  rw [hYg, raw_spectralSum_basis_independent hV hU g]
  exact rawSpectralSum_le_of_interval hU f g K hfg hX

/-- Every symmetric matrix has spectral images satisfying the order comparison.
The dimension and scalar interval bound have no positivity restrictions. -/
theorem exists_ordered_spectralImages (n : ℕ) (f g : ℝ → ℝ) (K : ℝ)
    (hfg : ∀ x : ℝ, |x| ≤ K → f x ≤ g x)
    (X : RealMatrix n) (hX : RawSymmetric X)
    (hbound : ‖NumStability.realMatrixContinuousLinearMap X‖ ≤ K) :
    ∃ Yf Yg : RealMatrix n,
      RawSpectralImage X f Yf ∧ RawSpectralImage X g Yg ∧ RawLE Yf Yg := by
  obtain ⟨Yf, hYf, _⟩ := existsUnique_spectralImage n X f hX
  obtain ⟨Yg, hYg, _⟩ := existsUnique_spectralImage n X g hX
  exact ⟨Yf, Yg, hYf, hYg, rawSpectralImage_le_of_interval f g K hfg hbound hYf hYg⟩

end NumStability.HDP.Matrix.RealSpectral
