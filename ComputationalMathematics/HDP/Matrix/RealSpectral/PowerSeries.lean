import ComputationalMathematics.HDP.Matrix.RealSpectral.FunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Ordered power series of real symmetric matrices

Scalar partial-sum convergence at each eigenvalue transfers to convergence of the
ordinary matrix partial sums. This includes conditionally convergent endpoints;
no unconditional summability or norm-radius bound is assumed. The exponential
corollary begins at index zero and identifies the limit with the spectral sum.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open Filter

namespace NumStability.HDP.Matrix.RealSpectral

/-- A scalar power series starting at index one transfers at every eigenvalue,
with arbitrary real center and coefficients, in every finite dimension. -/
theorem spectralSum_powerSeries {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData X lam U)
    (a : ℕ → ℝ) (c : ℝ) (f : ℝ → ℝ)
    (hf : ∀ i : Fin n, Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, a (k + 1) * (lam i - c) ^ (k + 1))
      atTop (nhds (f (lam i)))) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, a (k + 1) • (X - c • 1) ^ (k + 1))
      atTop (nhds (RawSpectralSum f lam U)) := by
  have hX := raw_data_isHermitian h
  have hterm (k : ℕ) :
      RawSpectralSum (fun x => a (k + 1) * (x - c) ^ (k + 1)) lam U =
        a (k + 1) • (X - c • 1) ^ (k + 1) := by
    rw [← native_cfc_eq_rawSpectralSum_of_data h]
    rw [cfc_const_mul (a (k + 1)) (fun x : ℝ => (x - c) ^ (k + 1)) X]
    congr 1
    rw [cfc_pow (fun x : ℝ => x - c) (k + 1) X]
    congr 1
    rw [cfc_sub (fun x : ℝ => x) (fun _ : ℝ => c) X, cfc_id' ℝ X, cfc_const c X]
    rw [Algebra.algebraMap_eq_smul_one]
  have hlim : Tendsto
      (fun N : ℕ => RawSpectralSum
        (fun x => ∑ k ∈ Finset.range N, a (k + 1) * (x - c) ^ (k + 1)) lam U)
      atTop (nhds (RawSpectralSum f lam U)) := by
    apply tendsto_pi_nhds.2
    intro r
    apply tendsto_pi_nhds.2
    intro s
    simp only [RawSpectralSum]
    exact tendsto_finsetSum Finset.univ (fun i _ => ((hf i).mul_const (U r i)).mul_const (U s i))
  convert hlim using 1
  funext N
  have heq : (fun x : ℝ => ∑ k ∈ Finset.range N, a (k + 1) * (x - c) ^ (k + 1)) =
      ∑ k ∈ Finset.range N, (fun x : ℝ => a (k + 1) * (x - c) ^ (k + 1)) := by
    funext x
    simp
  rw [← native_cfc_eq_rawSpectralSum_of_data h, heq, cfc_sum (fun k : ℕ => fun x : ℝ => a (k + 1) * (x - c) ^ (k + 1)) X (Finset.range N)
    (fun k _ => (continuous_const.mul ((continuous_id.sub continuous_const).pow (k + 1))).continuousOn)]
  apply Finset.sum_congr rfl
  intro k _
  exact (hterm k).symm.trans (native_cfc_eq_rawSpectralSum_of_data h _).symm


/-- The ordered exponential matrix series, including its identity term,
converges to the independently defined spectral exponential. -/
theorem spectralSum_exp_series_matrix {n : ℕ} {X : RealMatrix n}
    {lam : Fin n → ℝ} {U : RealMatrix n} (h : RawSpectralData X lam U) :
    Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (1 / (Nat.factorial k : ℝ)) • X ^ k)
      Filter.atTop (nhds (RawSpectralSum Real.exp lam U)) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hlim := hs.tendsto_sum_nat
  have hX := raw_data_isHermitian h
  have hexp : NormedSpace.exp X = RawSpectralSum Real.exp lam U := by
    rw [← CFC.real_exp_eq_normedSpace_exp hX]
    exact native_cfc_eq_rawSpectralSum_of_data h Real.exp
  rw [hexp] at hlim
  simpa only [one_div] using hlim


end NumStability.HDP.Matrix.RealSpectral
