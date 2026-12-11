import ComputationalMathematics.HDP.Matrix.RealSpectral.SpectralOrder
import ComputationalMathematics.HDP.Scalar.IndependentSums.Bernstein.Basic
import Mathlib.Tactic

/-!
# Quadratic bounds for real spectral exponentials

The scalar remainder is uniform on the closed interval [-K,K] and includes
both signs of its parameter. The same comparison bounds every valid real
spectral image of a symmetric matrix with the Euclidean operator bound.
The identity-plus-exponential comparison needs no sign or norm restriction.
-/
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
namespace NumStability.HDP.Matrix.RealSpectral.ExponentialBounds
open NumStability.HDP.Matrix.RealSpectral

/-- The upper quadratic coefficient is uniform on the whole closed interval. -/
theorem scalar_exp_mul_le_quadratic {theta K x : ℝ} (hwindow : |theta| * K < 3)
    (hx : |x| ≤ K) :
    Real.exp (theta * x) ≤ 1 + theta * x +
      ((theta ^ 2 / 2) / (1 - |theta| * K / 3)) * x ^ 2 := by
  have habs : |theta * x| ≤ |theta| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hsmall : |theta * x| < 3 := habs.trans_lt hwindow
  have hden : 0 < 1 - |theta| * K / 3 := by linarith
  have hdenle : 1 - |theta| * K / 3 ≤ 1 - |theta * x| / 3 := by linarith
  have hrem := NumStability.HDP.Scalar.IndependentSums.Bernstein.exp_le_one_add_add_geometric hsmall
  have hfrac : ((theta * x) ^ 2 / 2) / (1 - |theta * x| / 3) ≤
      ((theta * x) ^ 2 / 2) / (1 - |theta| * K / 3) :=
    div_le_div_of_nonneg_left (by positivity) hden hdenle
  have heq : ((theta * x) ^ 2 / 2) / (1 - |theta| * K / 3) =
      ((theta ^ 2 / 2) / (1 - |theta| * K / 3)) * x ^ 2 := by ring
  linarith [hfrac.trans_eq heq]

/-- No sign or norm restriction on the real symmetric input is required. -/
theorem identity_add_le_spectralExp {n : ℕ} {Z E : RealMatrix n}
    (hE : RawSpectralImage Z Real.exp E) : RawPSD (E - ((1 : RealMatrix n) + Z)) := by
  rcases hE with ⟨lam, U, hdata, rfl⟩
  have hs : RawSpectralSum (fun x : ℝ => 1 + x) lam U = (1 : RealMatrix n) + Z := by
    ext r s
    simp only [RawSpectralSum, add_mul, one_mul, Finset.sum_add_distrib,
      Matrix.add_apply, Matrix.one_apply]
    rw [hdata.2.2.1 r s, ← hdata.2.2.2.1 r s]
  have h := rawSpectralSum_le_of_pointwise (fun x : ℝ => 1 + x) Real.exp lam U
    (fun i => by simpa [add_comm] using Real.add_one_le_exp (lam i))
  change RawPSD (RawSpectralSum Real.exp lam U - RawSpectralSum (fun x : ℝ => 1 + x) lam U) at h
  simpa only [hs] using h


/-- Uniform scalar comparison transfers to every real spectral realization. -/
theorem spectralExp_le_quadratic {n : ℕ} {X E : RealMatrix n}
    {theta K : ℝ} (hwindow : |theta| * K < 3)
    (hbound : ‖NumStability.realMatrixContinuousLinearMap X‖ ≤ K)
    (hE : RawSpectralImage X (fun x => Real.exp (theta * x)) E) :
    RawPSD (((1 : RealMatrix n) + theta • X +
      ((theta ^ 2 / 2) / (1 - |theta| * K / 3)) • X ^ 2) - E) := by
  rcases hE with ⟨lam, U, hdata, rfl⟩
  let g : ℝ := (theta ^ 2 / 2) / (1 - |theta| * K / 3)
  have hpoly : RawSpectralSum (fun x : ℝ => 1 + theta * x + g * x ^ 2) lam U =
      (1 : RealMatrix n) + theta • X + g • X ^ 2 := by
    let a : Fin 3 → ℝ := ![1, theta, g]
    have hp := spectralSum_polynomial n 2 a X lam U hdata
    simpa [Fin.sum_univ_succ, a, add_assoc] using hp
  have h := rawSpectralSum_le_of_interval hdata
    (fun x => Real.exp (theta * x)) (fun x => 1 + theta * x + g * x ^ 2) K
    (fun x hx => scalar_exp_mul_le_quadratic hwindow hx) hbound
  change RawPSD (RawSpectralSum (fun x : ℝ => 1 + theta * x + g * x ^ 2) lam U -
    RawSpectralSum (fun x => Real.exp (theta * x)) lam U) at h
  simpa only [hpoly] using h

end NumStability.HDP.Matrix.RealSpectral.ExponentialBounds
