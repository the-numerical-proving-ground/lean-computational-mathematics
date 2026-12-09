import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.NormEstimation.OneNorm.FiniteIndex.Basic
import ComputationalMathematics.Algorithms.NormEstimation.OneNorm.LAPACK.Basic
import ComputationalMathematics.Algorithms.NormEstimation.OneNorm.PowerMethod.CondEstimation
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Source.ConditionEstimation.OneNorm.LAPACKNormEstimator.Basic

/-!
# LAPACKCounterexample Basic

Canonical destination for material split out of
`NumStability.Algorithms.One-norm condition estimation` by wave W10 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

namespace OneNormEstimationAnalysis

open scoped BigOperators

/-- A nonzero direction orthogonal to the three vectors sampled by the
    four-dimensional instance of the algorithm: `e`, `e₁`, and the
    alternating vector `b`. -/
def lapackEstimateCounterexampleV : Fin 4 → ℝ := fun i =>
  if i = 0 then 0 else if i = 1 then 11 else if i = 2 then -2 else -9

/-- The rank-one orthogonal projector used in the concrete instance of
    the. Its denominator is
    `vᵀv = 11² + 2² + 9² = 206`. -/
noncomputable def LapackEstimateCounterexampleP : Fin 4 → Fin 4 → ℝ :=
  fun i j => lapackEstimateCounterexampleV i * lapackEstimateCounterexampleV j / 206

/-- The counterexample family `A(θ) = I + θP`. -/
noncomputable def LapackEstimateCounterexampleA (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j => (if i = j then 1 else 0) + θ * LapackEstimateCounterexampleP i j

theorem LapackEstimateCounterexampleP_symmetric :
    ∀ i j, LapackEstimateCounterexampleP i j = LapackEstimateCounterexampleP j i := by
  intro i j
  simp only [LapackEstimateCounterexampleP]
  ring

/-- `Pe = 0`, the first annihilation relation. -/
theorem LapackEstimateCounterexampleP_mul_e (i : Fin 4) :
    ∑ j : Fin 4, LapackEstimateCounterexampleP i j = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_four, LapackEstimateCounterexampleP, lapackEstimateCounterexampleV] <;>
    norm_num

/-- `Pe₁ = 0`, the second annihilation relation. -/
theorem LapackEstimateCounterexampleP_mul_e1 (i : Fin 4) :
    ∑ j : Fin 4, LapackEstimateCounterexampleP i j * basisVec (0 : Fin 4) j = 0 := by
  fin_cases i <;>
    simp [LapackEstimateCounterexampleP, lapackEstimateCounterexampleV, basisVec]

/-- `Pb = 0`, where `b` is 's alternating vector. -/
theorem LapackEstimateCounterexampleP_mul_b (i : Fin 4) :
    ∑ j : Fin 4, LapackEstimateCounterexampleP i j * lapackAltVec (by omega : 1 < 4) j = 0 := by
  fin_cases i <;>
    simp [Fin.sum_univ_four, LapackEstimateCounterexampleP, lapackEstimateCounterexampleV, lapackAltVec,
      even_iff_two_dvd] <;>
    norm_num

/-- The exact family fixes the uniform starting vector used by. -/
theorem LapackEstimateCounterexampleA_mul_uniform (θ : ℝ) (i : Fin 4) :
    (∑ j : Fin 4, LapackEstimateCounterexampleA θ i j * ((1 : ℝ) / 4)) = 1 / 4 := by
  fin_cases i <;>
    simp [Fin.sum_univ_four, LapackEstimateCounterexampleA, LapackEstimateCounterexampleP, lapackEstimateCounterexampleV] <;>
    ring

/-- Symmetry and `Pe=0` imply `A(θ)ᵀe=e`, so the first power-method
    iteration satisfies its stopping test exactly. -/
theorem LapackEstimateCounterexampleAT_mul_e (θ : ℝ) (j : Fin 4) :
    ∑ i : Fin 4, LapackEstimateCounterexampleA θ i j = 1 := by
  fin_cases j <;>
    simp [Fin.sum_univ_four, LapackEstimateCounterexampleA, LapackEstimateCounterexampleP, lapackEstimateCounterexampleV] <;>
    ring

/-- The alternative vector sampled at the end of is also fixed. -/
theorem LapackEstimateCounterexampleA_mul_b (θ : ℝ) (i : Fin 4) :
    (∑ j : Fin 4, LapackEstimateCounterexampleA θ i j * lapackAltVec (by omega : 1 < 4) j) =
      lapackAltVec (by omega : 1 < 4) i := by
  fin_cases i <;>
    simp [Fin.sum_univ_four, LapackEstimateCounterexampleA, LapackEstimateCounterexampleP, lapackEstimateCounterexampleV,
      lapackAltVec, even_iff_two_dvd] <;>
    ring

/-- executable conclusion: the repository's bounded
     returns the estimate `1` on every member of the family. -/
theorem lapackEstimateCounterexampleLapackNormEstimator (θ : ℝ) :
    lapackNormEstimateGamma (by omega : 0 < 4) (LapackEstimateCounterexampleA θ) = 1 := by
  have hstart : oneNormPowerMethod (by omega : 0 < 4) (LapackEstimateCounterexampleA θ) 0 =
      ⟨(fun _ => (1 : ℝ) / 4), 1⟩ := by
    have hvals :
        (fun i : Fin 4 => ∑ j : Fin 4, LapackEstimateCounterexampleA θ i j * ((1 : ℝ) / 4)) =
          (fun _ => (1 : ℝ) / 4) := by
      funext i
      exact LapackEstimateCounterexampleA_mul_uniform θ i
    have hgamma : oneNormVec
        (fun i : Fin 4 => ∑ j : Fin 4,
          LapackEstimateCounterexampleA θ i j * ((1 : ℝ) / 4)) = 1 := by
      rw [hvals]
      simp [oneNormVec]
    change (⟨(fun _ : Fin 4 => (1 : ℝ) / 4),
      oneNormVec (fun i : Fin 4 => ∑ j : Fin 4,
        LapackEstimateCounterexampleA θ i j * ((1 : ℝ) / 4))⟩ : OneNormState 4) = _
    rw [hgamma]
  have hstep : oneNormStep (by omega : 0 < 4) (LapackEstimateCounterexampleA θ)
      ⟨(fun _ => (1 : ℝ) / 4), 1⟩ =
      (⟨(fun _ => (1 : ℝ) / 4), 1⟩, true) := by
    simp only [oneNormStep]
    simp_rw [LapackEstimateCounterexampleA_mul_uniform]
    simp [signVec, infNormVec, LapackEstimateCounterexampleAT_mul_e, oneNormVec]
  have hpower : oneNormPowerMethod (by omega : 0 < 4) (LapackEstimateCounterexampleA θ) 5 =
      ⟨(fun _ => (1 : ℝ) / 4), 1⟩ := by
    have hall : ∀ fuel : ℕ,
        oneNormPowerMethod (by omega : 0 < 4) (LapackEstimateCounterexampleA θ) fuel =
          ⟨(fun _ => (1 : ℝ) / 4), 1⟩ := by
      intro fuel
      induction fuel with
      | zero => exact hstart
      | succ fuel ih =>
          simp only [oneNormPowerMethod]
          rw [ih, hstep]
          rfl
    exact hall 5
  unfold lapackNormEstimateGamma lapackNormEstimator
  simp only [hpower]
  have hb : oneNormVec (lapackAltVec (by omega : 1 < 4)) = 6 := by
    have hthree : (3 : ℝ)⁻¹ * 3 = 1 := inv_mul_cancel₀ (by norm_num)
    have h0 : lapackAltVec (by omega : 1 < 4) (0 : Fin 4) = 1 := by
      norm_num [lapackAltVec, even_iff_two_dvd]
    have h1 : lapackAltVec (by omega : 1 < 4) (1 : Fin 4) = -(4 / 3 : ℝ) := by
      norm_num [lapackAltVec, even_iff_two_dvd]
      simp only [div_eq_mul_inv]
      nlinarith [hthree]
    have h2 : lapackAltVec (by omega : 1 < 4) (2 : Fin 4) = 5 / 3 := by
      norm_num [lapackAltVec, even_iff_two_dvd]
      simp only [div_eq_mul_inv]
      nlinarith [hthree]
    have h3 : lapackAltVec (by omega : 1 < 4) (3 : Fin 4) = -2 := by
      norm_num [lapackAltVec, even_iff_two_dvd]
      simp only [div_eq_mul_inv]
      nlinarith [hthree]
    simp only [oneNormVec, Fin.sum_univ_four, h0, h1, h2, h3, abs_neg]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 5 / 3)]
    ring
  have hAb : oneNormVec (fun i => ∑ j : Fin 4,
      LapackEstimateCounterexampleA θ i j * lapackAltVec (by omega : 1 < 4) j) = 6 := by
    simp_rw [LapackEstimateCounterexampleA_mul_b]
    exact hb
  simp [hAb, hb]

/-- The true one-norm grows linearly along the counterexample family.  Thus
    the estimate-to-norm ratio can be made arbitrarily small. -/
theorem oneNorm_lower (θ : ℝ) (hθ : 0 ≤ θ) :
    1 + (121 / 103 : ℝ) * θ ≤ oneNorm (LapackEstimateCounterexampleA θ) := by
  have hcol := col_sum_le_oneNorm (LapackEstimateCounterexampleA θ) (1 : Fin 4)
  rw [Fin.sum_univ_four] at hcol
  simp [LapackEstimateCounterexampleA, LapackEstimateCounterexampleP, lapackEstimateCounterexampleV] at hcol
  have hmain : 0 ≤ 1 + θ * ((11 : ℝ) * 11 / 206) := by positivity
  have habsθ : |θ| = θ := abs_of_nonneg hθ
  rw [abs_of_nonneg hmain, habsθ] at hcol
  norm_num at hcol ⊢
  linarith

end OneNormEstimationAnalysis
end NumStability
