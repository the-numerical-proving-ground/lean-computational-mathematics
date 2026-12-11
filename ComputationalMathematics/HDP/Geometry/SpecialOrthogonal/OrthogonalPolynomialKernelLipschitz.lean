import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelConvolution
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusMultiplication

/-!
# Chordal Lipschitz preservation by the actual normalized kernel convolution

The pointwise distance is the existing unnormalized Frobenius norm of
A.val-B.val. Orthogonal left multiplication preserves that norm, and the
nonnegative unit-Haar-mass kernel preserves the same Lipschitz constant.
No additional SO metric instance is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Topology ContDiff Manifold NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelLipschitz
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialKernelProbability OrthogonalPolynomialKernelConvolution FrobeniusMultiplication
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

theorem norm_chordal_left_mul {n : ℕ} (C A B : SpecialOrthogonal n) :
    ‖(C * A).val - (C * B).val‖ = ‖A.val - B.val‖ := by
  change ‖C.val * A.val - C.val * B.val‖ = ‖A.val - B.val‖
  rw [← Matrix.mul_sub]
  exact norm_mul_left C.val (Matrix.mem_specialOrthogonalGroup_iff.mp C.property).1 _

/-- The exact original Frobenius chordal bound is preserved, with no loss in its constant. -/
theorem leftConvolution_chordal_lipschitz {n : ℕ} (m : ℕ)
    (f : C(SpecialOrthogonal n, ℝ)) (L : ℝ≥0)
    (hf : ∀ A B : SpecialOrthogonal n, |f A - f B| ≤ (L : ℝ) * ‖A.val - B.val‖)
    (A B : SpecialOrthogonal n) :
    |leftConvolution n m f A - leftConvolution n m f B| ≤
      (L : ℝ) * ‖A.val - B.val‖ := by
  let k := fun C : SpecialOrthogonal n => normalizedSeed n m C
  have hk : Integrable k (probabilityHaar n) :=
    (normalizedSeed n m).contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace k)
  have hi (D : SpecialOrthogonal n) : Integrable (fun C => k C * f (C * D)) (probabilityHaar n) :=
    ((normalizedSeed n m).contMDiff.continuous.mul
      (f.continuous.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [leftConvolution_apply, leftConvolution_apply, ← integral_sub (hi A) (hi B)]
  change ‖∫ C, k C * f (C * A) - k C * f (C * B) ∂probabilityHaar n‖ ≤
    (L : ℝ) * ‖A.val - B.val‖
  calc
    _ ≤ ∫ C, ‖k C * f (C * A) - k C * f (C * B)‖ ∂probabilityHaar n :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ C, k C * ((L : ℝ) * ‖A.val - B.val‖) ∂probabilityHaar n := by
      apply integral_mono ((hi A).sub (hi B)).norm (hk.mul_const _)
      intro C
      have h := hf (C * A) (C * B)
      rw [norm_chordal_left_mul] at h
      change ‖k C * f (C * A) - k C * f (C * B)‖ ≤
        k C * ((L : ℝ) * ‖A.val - B.val‖)
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (normalizedSeed_nonneg n m C),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h (normalizedSeed_nonneg n m C)
    _ = (L : ℝ) * ‖A.val - B.val‖ := by
      rw [integral_mul_const]
      change (∫ C, normalizedSeed n m C ∂probabilityHaar n) * _ = _
      rw [integral_normalizedSeed, one_mul]

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelLipschitz
