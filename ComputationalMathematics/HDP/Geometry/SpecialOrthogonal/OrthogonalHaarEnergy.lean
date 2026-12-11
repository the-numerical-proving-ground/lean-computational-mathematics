import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatInterpolation
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameMaximumPrinciple
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Actual Haar Dirichlet energy and vanishing frame differential

Finite summation of the actual invariant-frame integration-by-parts theorem
gives the actual polarized energy identity. Nonnegative continuous Gamma and
the actual Haar open-positive measure upgrade zero integral to pointwise zero.
The full normalized skew basis and the actual invertible left readout then
make every actual directional derivative vanish. No connectedness, global
constancy, spectral-kernel or ergodicity profile is a premise or conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarEnergy
open OrthogonalLinearization OrthogonalFixedSkew Frobenius FrobeniusInnerProduct
  OrthogonalFrameScalarCalculus OrthogonalFrameSumSquares OrthogonalFrameGammaTwo
  OrthogonalFrameMaximumPrinciple OrthogonalHaarIntegrationByParts
  OrthogonalTangentFrame OrthogonalTangentKernel OrthogonalLieBracket
  OrthogonalFiniteSmoothHeat OrthogonalPolynomialHeatInterpolation
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real `n × n` matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) := matrixInnerProductSpace n
/-- The Frobenius inner product on real skew-symmetric `n × n` matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) := skewInnerProductSpace n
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

/-- The actual named Haar probability is positive on nonempty open sets. -/
theorem probabilityHaar_isOpenPosMeasure (n : ℕ) :
    Measure.IsOpenPosMeasure (probabilityHaar n) := by
  unfold probabilityHaar
  infer_instance
local instance haarOpenPos (n : ℕ) : Measure.IsOpenPosMeasure (probabilityHaar n) :=
  probabilityHaar_isOpenPosMeasure n

/-- The actual polarized Dirichlet identity, derived from finite actual IBP. -/
theorem integral_mul_generator_eq_neg_crossGamma {n : ℕ} (f g : Smooth n) :
    (∫ A, f A * specialFrameSumSquares g A ∂probabilityHaar n) =
      -(∫ A, crossGamma n f g A ∂probabilityHaar n) := by
  classical
  have hL : (fun A => f A * specialFrameSumSquares g A) =
      (fun A => ∑ i : SkewOrthonormalBasis.UpperPair n,
        f A * specialFrameDeriv (SkewOrthonormalBasis.basis n i)
          (specialFrameDeriv (SkewOrthonormalBasis.basis n i) g) A) := by
    funext A
    rw [specialFrameSumSquares_apply, Finset.mul_sum]
  have hG : (fun A => crossGamma n f g A) =
      (fun A => ∑ i : SkewOrthonormalBasis.UpperPair n,
        specialFrameDeriv (SkewOrthonormalBasis.basis n i) f A *
          specialFrameDeriv (SkewOrthonormalBasis.basis n i) g A) := by
    funext A
    rw [crossGamma_apply]
    simp only [smooth_sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  have hLI (i : SkewOrthonormalBasis.UpperPair n) :
      Integrable (fun A => f A * specialFrameDeriv (SkewOrthonormalBasis.basis n i)
        (specialFrameDeriv (SkewOrthonormalBasis.basis n i) g) A) (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using! special_smooth_integrable
      (f * specialFrameDeriv (SkewOrthonormalBasis.basis n i)
        (specialFrameDeriv (SkewOrthonormalBasis.basis n i) g))
  have hGI (i : SkewOrthonormalBasis.UpperPair n) :
      Integrable (fun A => specialFrameDeriv (SkewOrthonormalBasis.basis n i) f A *
        specialFrameDeriv (SkewOrthonormalBasis.basis n i) g A) (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using! special_smooth_integrable
      (specialFrameDeriv (SkewOrthonormalBasis.basis n i) f *
        specialFrameDeriv (SkewOrthonormalBasis.basis n i) g)
  have hi (i : SkewOrthonormalBasis.UpperPair n) :
      (∫ A, f A * specialFrameDeriv (SkewOrthonormalBasis.basis n i)
        (specialFrameDeriv (SkewOrthonormalBasis.basis n i) g) A ∂probabilityHaar n) =
      -(∫ A, specialFrameDeriv (SkewOrthonormalBasis.basis n i) f A *
        specialFrameDeriv (SkewOrthonormalBasis.basis n i) g A ∂probabilityHaar n) := by
    simpa only [mul_comm] using integral_mul_specialFrameDeriv_eq_neg
      (SkewOrthonormalBasis.basis n i) f (specialFrameDeriv (SkewOrthonormalBasis.basis n i) g)
  rw [hL, hG, integral_finsetSum Finset.univ (fun i _ => hLI i),
    integral_finsetSum Finset.univ (fun i _ => hGI i)]
  simp_rw [hi]
  simp only [Finset.sum_neg_distrib]

/-- The actual diagonal energy is the actual normalized frame Gamma. -/
theorem integral_mul_generator_eq_neg_gamma {n : ℕ} (f : Smooth n) :
    (∫ A, f A * specialFrameSumSquares f A ∂probabilityHaar n) =
      -(∫ A, specialFrameGamma f A ∂probabilityHaar n) := by
  simpa only [crossGamma_self] using integral_mul_generator_eq_neg_crossGamma f f

theorem specialFrameGamma_nonneg {n : ℕ} (f : Smooth n) (A : SpecialOrthogonal n) :
    0 ≤ specialFrameGamma f A := by
  rw [specialFrameGamma_apply]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- Zero actual generator forces pointwise zero Gamma through actual Haar
positivity, not a supplied kernel/ergodicity premise. -/
theorem specialFrameGamma_eq_zero_of_generator_eq_zero {n : ℕ}
    (f : Smooth n) (hL : specialFrameSumSquares f = 0) (A : SpecialOrthogonal n) :
    specialFrameGamma f A = 0 := by
  have h := integral_mul_generator_eq_neg_gamma f
  rw [hL] at h
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, integral_zero] at h
  have hI : (∫ B, specialFrameGamma f B ∂probabilityHaar n) = 0 := by linarith
  have hae : (fun B => specialFrameGamma f B) =ᵐ[probabilityHaar n] 0 :=
    (integral_eq_zero_iff_of_nonneg (specialFrameGamma_nonneg f)
      (special_smooth_integrable (specialFrameGamma f))).mp hI
  have heq : (fun B => specialFrameGamma f B) = 0 :=
    ((specialFrameGamma f).contMDiff.continuous.ae_eq_iff_eq
      (probabilityHaar n) continuous_zero).mp hae
  exact congrFun heq A

/-- Every full-basis derivative vanishes at a point where actual Gamma is zero. -/
theorem basisFrameDeriv_eq_zero_of_gamma_eq_zero {n : ℕ}
    (f : Smooth n) (A : SpecialOrthogonal n) (hG : specialFrameGamma f A = 0)
    (i : SkewOrthonormalBasis.UpperPair n) :
    specialFrameDeriv (SkewOrthonormalBasis.basis n i) f A = 0 := by
  have hi : (specialFrameDeriv (SkewOrthonormalBasis.basis n i) f A) ^ 2 ≤
      ∑ j : SkewOrthonormalBasis.UpperPair n,
        (specialFrameDeriv (SkewOrthonormalBasis.basis n j) f A) ^ 2 :=
    Finset.single_le_sum (fun j _ =>
      sq_nonneg (specialFrameDeriv (SkewOrthonormalBasis.basis n j) f A)) (Finset.mem_univ i)
  rw [← specialFrameGamma_apply, hG] at hi
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

/-- FULL normalized-basis reconstruction makes every actual invariant-frame
derivative vanish; empty index dimensions are included automatically. -/
theorem specialFrameDeriv_eq_zero_of_gamma_eq_zero {n : ℕ}
    (f : Smooth n) (A : SpecialOrthogonal n) (hG : specialFrameGamma f A = 0)
    (K : Skew n) : specialFrameDeriv K f A = 0 := by
  classical
  let l : Skew n →ₗ[ℝ] ℝ :=
    { toFun := fun J => specialFrameDeriv J f A
      map_add' := by
        intro J M
        exact congrArg (fun g : Smooth n => g A) (specialFrameDeriv_direction_add J M f)
      map_smul' := by
        intro c J
        exact congrArg (fun g : Smooth n => g A) (specialFrameDeriv_direction_smul c J f) }
  calc
    specialFrameDeriv K f A = l K := rfl
    _ = l (∑ i, inner ℝ (SkewOrthonormalBasis.basis n i) K • SkewOrthonormalBasis.basis n i) :=
      congrArg l ((SkewOrthonormalBasis.basis n).sum_repr' K).symm
    _ = ∑ i, inner ℝ (SkewOrthonormalBasis.basis n i) K * l (SkewOrthonormalBasis.basis n i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [show l (SkewOrthonormalBasis.basis n i) = 0 from
        basisFrameDeriv_eq_zero_of_gamma_eq_zero f A hG i, mul_zero]

/-- The actual invertible frame readout reconstructs every tangent vector;
therefore actual Gamma zero implies the actual scalar mfderiv is zero. -/
theorem modelDerivative_eq_zero_of_gamma_eq_zero {n : ℕ}
    (f : Smooth n) (A : SpecialOrthogonal n) (hG : specialFrameGamma f A = 0) :
    modelDerivative (E := Skew n) (F := ℝ) f A = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have h := specialFrameDeriv_eq_zero_of_gamma_eq_zero f A hG (specialLeftReadout A v)
  rw [specialFrameDeriv_apply, specialFrame_eq_readout_symm,
    ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

/-- Unconditional actual-L-kernel consequence: the real scalar differential
vanishes everywhere. Global constancy still requires genuine SO connectedness. -/
theorem modelDerivative_eq_zero_of_generator_eq_zero {n : ℕ}
    (f : Smooth n) (hL : specialFrameSumSquares f = 0) (A : SpecialOrthogonal n) :
    modelDerivative (E := Skew n) (F := ℝ) f A = 0 :=
  modelDerivative_eq_zero_of_gamma_eq_zero f A
    (specialFrameGamma_eq_zero_of_generator_eq_zero f hL A)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarEnergy
