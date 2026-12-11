import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinBounds

/-!
# BernsteinReflection

Reflected one-sided Bernstein bounds and the actual norm-event union.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.RealSpectral
open NumStability
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.SumMGF
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization
open NumStability.MatrixInequalities.GoldenThompson

/-- The real normed space structure on real square matrices for the entrywise sup norm. -/
local instance bernsteinReflectionRealNS {n : ℕ} : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real square matrices. -/
local instance bernsteinReflectionRealMS {n : ℕ} : MeasurableSpace (RealMatrix n) := borel _
local instance bernsteinReflectionRealBS {n : ℕ} : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel σ-algebra on complex square `CStarMatrix` matrices. -/
local instance bernsteinReflectionComplexMS {n : ℕ} : MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance bernsteinReflectionComplexBS {n : ℕ} : BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance bernsteinReflectionComplexFD {n : ℕ} : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
local instance bernsteinReflectionRealFD {n : ℕ} : FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _
/-- The normed `ℚ`-algebra on complex `CStarMatrix` matrices, by restricting scalars from `ℂ`. -/
local instance bernsteinReflectionRatNA {n : ℕ} : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _


/-- The reflected family has exactly the original matrix variance. -/
lemma reflection_variance {n : ℕ} {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : κ → Ω → RealMatrix n) :
    (∑ i, ∫ ω, (-X i ω) * (-X i ω) ∂μ) =
      ∑ i, ∫ ω, X i ω * X i ω ∂μ := by
  simp only [neg_mul_neg]

/-- Reflection gives the other one-sided factor-n bound, without any commutativity. -/
theorem real_reflected_largest_tail_chernoff {n : ℕ} (hn : 0 < n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → RealMatrix n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    {theta K t : ℝ} (htheta : 0 ≤ theta) (ht : 0 ≤ t)
    (hwin : |theta| * K < 3)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ) :
    μ.real {ω | t ≤ largestEigenvalue (-(∑ i, X i ω))} ≤
      (n : ℝ) * Real.exp (((theta^2/2)/(1-|theta| *K/3)) *
        realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) - theta*t) := by
  let Y : κ → Ω → RealMatrix n := fun i ω => -X i ω
  have hYsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (Y i ω) := by
    intro i
    filter_upwards [hsym i] with ω hω
    intro r s
    simpa only [Y, Matrix.neg_apply] using congrArg Neg.neg (hω r s)
  have hYmean : ∀ i, (∫ ω, Y i ω ∂μ) = 0 := by
    intro i
    simp only [Y, integral_neg, hmean i, neg_zero]
  have hYbound : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (Y i ω) ≤ K := by
    intro i
    filter_upwards [hb i] with ω hω
    change ‖NumStability.HDP.Matrix.realMatrixContinuousLinearMapLinear n n (-X i ω)‖ ≤ K
    simpa only [map_neg, norm_neg] using! hω
  have hYi : iIndepFun Y μ := hind.comp (fun _ A => -A)
    (fun _ => continuous_neg.measurable)
  have h := real_largest_tail_chernoff hn μ Y (fun i => (hm i).neg)
    hYsym hYmean htheta ht hwin hYbound hYi
  simpa only [Y, Finset.sum_neg_distrib, neg_mul_neg] using h

/-- Actual symmetric spectral extrema identify the norm event with the union of two one-sided events. -/
@[nolint unusedArguments]
lemma real_norm_tail_le_largest_union {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → RealMatrix n) (hsym : ∀ᵐ ω ∂μ, RawSymmetric (A ω)) (t : ℝ) :
    μ.real {ω | t ≤ realMatrixOperatorNorm (A ω)} ≤
      μ.real {ω | t ≤ largestEigenvalue (A ω)} +
      μ.real {ω | t ≤ largestEigenvalue (-A ω)} := by
  have he : {ω | t ≤ realMatrixOperatorNorm (A ω)} =ᵐ[μ]
      (Set.union {ω | t ≤ largestEigenvalue (A ω)}
        {ω | t ≤ largestEigenvalue (-A ω)} : Set Ω) := by
    filter_upwards [hsym] with ω hω
    obtain ⟨lam, U, hd⟩ := exists_raw_data (A ω) hω
    have hnorm := (euclidean_operator_norm_eq_sup_abs hn hd).trans (sup_abs_eq_two_extrema hn hd)
    change (t ≤ realMatrixOperatorNorm (A ω)) ↔
      (t ≤ largestEigenvalue (A ω) ∨ t ≤ largestEigenvalue (-A ω))
    rw [hnorm, le_max_iff]
  rw [measureReal_congr he]
  exact measureReal_union_le _ _


/-- The other largest eigenvalue has the same exact factor-n rational bound. -/
theorem real_reflected_largest_tail_bernstein_guarded {n : ℕ} (hn : 0 < n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → RealMatrix n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    {K t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ)
    (hD : realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) + K*t/3 ≠ 0) :
    μ.real {ω | t ≤ largestEigenvalue (-(∑ i, X i ω))} ≤
      (n : ℝ) * Real.exp (-(t^2/2) /
        (realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) + K*t/3)) := by
  let Y : κ → Ω → RealMatrix n := fun i ω => -X i ω
  have hYsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (Y i ω) := by
    intro i
    filter_upwards [hsym i] with ω hω
    intro r s
    simpa only [Y, Matrix.neg_apply] using congrArg Neg.neg (hω r s)
  have hYmean : ∀ i, (∫ ω, Y i ω ∂μ) = 0 := by
    intro i
    simp only [Y, integral_neg, hmean i, neg_zero]
  have hYbound : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (Y i ω) ≤ K := by
    intro i
    filter_upwards [hb i] with ω hω
    change ‖NumStability.HDP.Matrix.realMatrixContinuousLinearMapLinear n n (-X i ω)‖ ≤ K
    simpa only [map_neg, norm_neg] using! hω
  have hYi : iIndepFun Y μ := hind.comp (fun _ A => -A)
    (fun _ => continuous_neg.measurable)
  have hDY : realMatrixOperatorNorm (∑ i, ∫ ω, Y i ω * Y i ω ∂μ) + K*t/3 ≠ 0 := by
    simpa only [Y, neg_mul_neg] using hD
  have h := real_largest_tail_bernstein_guarded hn μ Y (fun i => (hm i).neg)
    hYsym hYmean ht hYbound hYi hDY
  simpa only [Y, Finset.sum_neg_distrib, neg_mul_neg] using h


end NumStability.HDP.Matrix.RealSpectral
