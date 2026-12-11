import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalSmoothErgodicity
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatProperties
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual Dirichlet and L2 positivity on mean-zero polynomial functions

The quantities are the literal actual Haar integrals of frame Gamma and f².
Actual Haar open positivity makes zero Dirichlet energy equivalent to the
actual frame operator kernel, hence to actual constants by proved SO geometry.
The actual Haar-mean kernel inside the original polynomial image subspace
therefore has strictly positive Dirichlet and L2 energy away from zero.
No spectral gap, coercivity constant, connectedness or heat profile is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalDirichletDefiniteness
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFiniteSmoothHeat
  OrthogonalFrameScalarCalculus OrthogonalFrameSumSquares OrthogonalFrameGammaTwo
  OrthogonalHaarIntegrationByParts OrthogonalHaarEnergy OrthogonalFiniteHeatProperties
  OrthogonalPolynomialFunctions SpecialOrthogonalSmoothErgodicity
/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen charted-space structure on the special orthogonal group, modelled on
skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The special orthogonal group carries the Borel σ-algebra of the Frobenius topology. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n
local instance haarOpenPos (n : ℕ) : Measure.IsOpenPosMeasure (probabilityHaar n) :=
  probabilityHaar_isOpenPosMeasure n

/-- Literal actual Haar Dirichlet energy for the normalized frame operator. -/
def dirichletEnergy {n : ℕ} (f : Smooth n) : ℝ :=
  ∫ A, specialFrameGamma f A ∂probabilityHaar n

/-- Literal actual Haar L2 energy, with no replacement of any function-space norm. -/
def l2Energy {n : ℕ} (f : Smooth n) : ℝ := ∫ A, (f A) ^ 2 ∂probabilityHaar n

theorem dirichletEnergy_nonneg {n : ℕ} (f : Smooth n) : 0 ≤ dirichletEnergy f :=
  integral_nonneg (specialFrameGamma_nonneg f)

theorem l2Energy_nonneg {n : ℕ} (f : Smooth n) : 0 ≤ l2Energy f :=
  integral_nonneg (fun A => sq_nonneg (f A))

/-- The actual nonnegative energy kernel is exactly the actual frame operator kernel. -/
theorem dirichletEnergy_eq_zero_iff_generator_eq_zero {n : ℕ} (f : Smooth n) :
    dirichletEnergy f = 0 ↔ specialFrameSumSquares f = 0 := by
  constructor
  · intro hD
    have hae : (fun A => specialFrameGamma f A) =ᵐ[probabilityHaar n] 0 :=
      (integral_eq_zero_iff_of_nonneg (specialFrameGamma_nonneg f)
        (special_smooth_integrable (specialFrameGamma f))).mp hD
    have hGamma : ∀ A, specialFrameGamma f A = 0 := by
      have heq := ((specialFrameGamma f).contMDiff.continuous.ae_eq_iff_eq
        (probabilityHaar n) continuous_zero).mp hae
      exact fun A => congrFun heq A
    have hX (K : Skew n) : specialFrameDeriv K f = 0 := by
      apply ContMDiffMap.ext
      intro A
      exact specialFrameDeriv_eq_zero_of_gamma_eq_zero f A (hGamma A) K
    have hz (K : Skew n) : specialFrameDeriv K (0 : Smooth n) = 0 :=
      (specialFrameDerivation n K).map_zero
    simp only [specialFrameSumSquares, hX, hz, Finset.sum_const_zero]
  · intro hL
    have heq : (fun A => specialFrameGamma f A) = (fun _ => (0 : ℝ)) :=
      funext (fun A => specialFrameGamma_eq_zero_of_generator_eq_zero f hL A)
    unfold dirichletEnergy
    rw [heq]
    exact integral_zero _ _

/-- Zero actual Dirichlet energy means actual global constancy on SO, in every dimension. -/
theorem dirichletEnergy_eq_zero_iff_value_at_one {n : ℕ} (f : Smooth n) :
    dirichletEnergy f = 0 ↔ ∀ A : SpecialOrthogonal n, f A = f 1 :=
  (dirichletEnergy_eq_zero_iff_generator_eq_zero f).trans (generator_eq_zero_iff_value_at_one f)

/-- Nonzero genuine smooth functions have strictly positive actual Haar L2 energy. -/
theorem l2Energy_pos {n : ℕ} (f : Smooth n) (hf : f ≠ 0) : 0 < l2Energy f := by
  classical
  have hex : ∃ A : SpecialOrthogonal n, f A ≠ 0 := by
    by_contra h
    apply hf
    apply ContMDiffMap.ext
    intro A
    exact not_ne_iff.mp (fun hA => h ⟨A, hA⟩)
  obtain ⟨A, hA⟩ := hex
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (f.contMDiff.continuous.pow 2) (HasCompactSupport.of_compactSpace _)
    (fun B => sq_nonneg (f B)) (pow_ne_zero 2 hA)

/-- The actual Haar-mean-zero submodule of the original bounded polynomial image. -/
def polynomialMeanZero (n d : ℕ) : Submodule ℝ (polynomialSpace n d) :=
  (haarMeanLinear (polynomialSpace n d)).ker

@[simp] theorem polynomialMeanZero_mem {n d : ℕ} (f : polynomialSpace n d) :
    f ∈ polynomialMeanZero n d ↔ (∫ A, f.val A ∂probabilityHaar n) = 0 := Iff.rfl

/-- Mean zero removes precisely the genuine constant kernel, so actual
Dirichlet energy is strictly positive for every nonzero actual mean-zero vector. -/
theorem dirichletEnergy_pos_meanZero {n d : ℕ} (f : polynomialMeanZero n d)
    (hf : f ≠ 0) : 0 < dirichletEnergy f.val.val := by
  by_contra hnot
  have hzero : dirichletEnergy f.val.val = 0 :=
    le_antisymm (le_of_not_gt hnot) (dirichletEnergy_nonneg f.val.val)
  have hcst := (dirichletEnergy_eq_zero_iff_value_at_one f.val.val).mp hzero
  have hm : (∫ A, f.val.val A ∂probabilityHaar n) = 0 := f.property
  have hfun : (fun A => f.val.val A) = (fun _ => f.val.val 1) := funext hcst
  rw [hfun] at hm
  have hc : f.val.val 1 = 0 := by simpa using hm
  apply hf
  apply Subtype.ext
  apply Subtype.ext
  apply ContMDiffMap.ext
  intro A
  exact (hcst A).trans hc

/-- The same actual mean-zero space inherits positive L2 energy away from zero. -/
theorem l2Energy_pos_meanZero {n d : ℕ} (f : polynomialMeanZero n d)
    (hf : f ≠ 0) : 0 < l2Energy f.val.val := by
  apply l2Energy_pos
  intro hzero
  apply hf
  apply Subtype.ext
  apply Subtype.ext
  exact hzero

end NumStability.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalDirichletDefiniteness
