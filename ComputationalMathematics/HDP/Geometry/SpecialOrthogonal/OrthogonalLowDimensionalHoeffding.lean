import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalChordalPolynomialApproximation
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGeometry
import Mathlib.Probability.Moments.SubGaussian

/-!
# Actual bounded-variable Haar MGF for the low-dimensional bridge

The original unnormalized Frobenius norm of every SO matrix is sqrt(n), so
its chordal diameter is at most 2sqrt(n). Chordal Lipschitz observables lie in
a bounded interval; the genuine Hoeffding lemma gives their centered Haar MGF.
For 1 ≤ n ≤ 2 the coefficient is at most 8L²/n. No smoothness or new metric
instance is required, and L=0 remains included.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLowDimensionalHoeffding
open OrthogonalLinearization Frobenius OrthogonalFrameGradientBound
  OrthogonalPolynomialKernelGeometry OrthogonalChordalPolynomialApproximation
/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Borel σ-algebra of the Frobenius metric on special orthogonal matrices. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

private theorem norm_special_eq_sqrt {n : ℕ} (A : SpecialOrthogonal n) :
    ‖A.val‖ = Real.sqrt (n : ℝ) := by
  calc
    _ = Real.sqrt (‖A.val‖^2) := (Real.sqrt_sq (norm_nonneg A.val)).symm
    _ = _ := congrArg Real.sqrt (norm_special_sq A)

theorem frobeniusDistance_le_two_sqrt {n : ℕ} (A B : SpecialOrthogonal n) :
    frobeniusDistance n A B ≤ 2 * Real.sqrt (n : ℝ) := by
  rw [frobeniusDistance_eq_norm_sub]
  calc
    _ ≤ ‖A.val‖ + ‖B.val‖ := norm_sub_le _ _
    _ = Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := by rw [norm_special_eq_sqrt, norm_special_eq_sqrt]
    _ = _ := by ring

/-- A true pointwise bounded interval follows from the original named Frobenius condition. -/
theorem chordal_oscillation_bound {n : ℕ} (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) (A : SpecialOrthogonal n) :
    |f A - f 1| ≤ 2 * (L : ℝ) * Real.sqrt (n : ℝ) := by
  calc
    _ ≤ (L : ℝ) * frobeniusDistance n A 1 := hLip A 1
    _ ≤ (L : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (frobeniusDistance_le_two_sqrt A 1) L.coe_nonneg
    _ = _ := by ring

/-- Genuine Haar-centered Hoeffding bound, valid in all dimensions as a bounded-variable estimate. -/
theorem bounded_haar_centered_mgf_le {n : ℕ} (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) (t : ℝ) :
    (∫ A, Real.exp (t * (f A - ∫ B, f B ∂probabilityHaar n)) ∂probabilityHaar n) ≤
      Real.exp (2 * (n : ℝ) * (L : ℝ)^2 * t^2) := by
  let R := 2 * (L : ℝ) * Real.sqrt (n : ℝ)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) L.coe_nonneg) (Real.sqrt_nonneg _)
  have hIcc : ∀ A : SpecialOrthogonal n, f A ∈ Icc (f 1 - R) (f 1 + R) := by
    intro A
    have h := abs_le.mp (chordal_oscillation_bound f L hLip A)
    constructor <;> dsimp only [R] at * <;> linarith
  have hm := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (μ := probabilityHaar n) (X := f)
    (chordal_lipschitz_continuous f L hLip).measurable.aemeasurable
    (ae_of_all _ hIcc)
  have h := hm.mgf_le t
  change (∫ A, Real.exp (t * (f A - ∫ B, f B ∂probabilityHaar n)) ∂probabilityHaar n) ≤
    Real.exp (((‖(f 1 + R) - (f 1 - R)‖ / 2)^2) * t^2 / 2) at h
  have hwidth : (f 1 + R) - (f 1 - R) = 2 * R := by ring
  rw [hwidth, Real.norm_of_nonneg (mul_nonneg (by norm_num) hR)] at h
  have hhalf : 2 * R / 2 = R := by ring
  have hR2 : R^2 = 4 * (L : ℝ)^2 * (n : ℝ) := by
    dsimp only [R]
    calc
      (2 * (L : ℝ) * Real.sqrt (n : ℝ))^2 = 4 * (L : ℝ)^2 * (Real.sqrt (n : ℝ))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have he : ((2 * R / 2)^2) * t^2 / 2 = 2 * (n : ℝ) * (L : ℝ)^2 * t^2 := by
    rw [hhalf, hR2]
    ring
  simpa only [he] using h

/-- The actual bounded Haar MGF has the common 8/n rate in dimensions one and two. -/
theorem lowDimensional_haar_centered_mgf_le {n : ℕ} (hn0 : 1 ≤ n) (hn2 : n ≤ 2)
    (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) (t : ℝ) :
    (∫ A, Real.exp (t * (f A - ∫ B, f B ∂probabilityHaar n)) ∂probabilityHaar n) ≤
      Real.exp ((8 * (L : ℝ)^2 / (n : ℝ)) * t^2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn0)
  have hnle : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
  have hnsq : (n : ℝ)^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnle) (show (0 : ℝ) ≤ 2 + (n : ℝ) by positivity)]
  have hc : 2 * (n : ℝ) ≤ 8 / (n : ℝ) := (le_div_iff₀ hnpos).mpr (by nlinarith)
  apply (bounded_haar_centered_mgf_le f L hLip t).trans
  apply Real.exp_le_exp.mpr
  calc
    _ = (2 * (n : ℝ)) * ((L : ℝ)^2 * t^2) := by ring
    _ ≤ (8 / (n : ℝ)) * ((L : ℝ)^2 * t^2) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLowDimensionalHoeffding
