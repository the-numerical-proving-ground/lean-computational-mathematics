import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFrameInvariance
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGammaTwo

/-!
# Polynomial degree bounds for products and frame Gamma expressions

Products of actual smooth polynomial images of degrees d and e belong to the
same image of degree d+e. The actual Gamma and Gamma2 expressions of a degree-d
function therefore belong to the actual degree-(d+d) image. The proof uses the
proved invariance of these actual spaces under frame derivatives and the
original frame sum of squares, in every natural dimension including zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialGamma
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalPolynomialFunctions
  OrthogonalPolynomialFrameInvariance OrthogonalFrameScalarCalculus OrthogonalFrameGammaTwo
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- Degree addition for actual polynomial-function images. -/
theorem polynomialSpace_mul_mem {n d e : ℕ} (f g : SmoothFunctions n)
    (hf : f ∈ polynomialSpace n d) (hg : g ∈ polynomialSpace n e) :
    f * g ∈ polynomialSpace n (d + e) := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hf
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hg
  refine Submodule.mem_map.mpr ⟨p * q, ?_, ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree] at hp hq ⊢
    exact (MvPolynomial.totalDegree_mul p q).trans (add_le_add hp hq)
  · exact map_mul (polynomialEval n) p q

/-- The actual squared frame-gradient sum has degree at most d+d. -/
theorem specialFrameGamma_mem_polynomialSpace {n d : ℕ} (f : SmoothFunctions n)
    (hf : f ∈ polynomialSpace n d) : specialFrameGamma f ∈ polynomialSpace n (d + d) := by
  unfold specialFrameGamma
  apply (polynomialSpace n (d+d)).sum_mem
  intro i _
  exact polynomialSpace_mul_mem _ _
    (specialFrameDeriv_mem_polynomialSpace (SkewOrthonormalBasis.basis n i) f hf)
    (specialFrameDeriv_mem_polynomialSpace (SkewOrthonormalBasis.basis n i) f hf)

/-- The actual Gamma2 expression belongs to the same degree-(d+d) image. -/
theorem specialFrameGamma2_mem_polynomialSpace {n d : ℕ} (f : SmoothFunctions n)
    (hf : f ∈ polynomialSpace n d) : specialFrameGamma2 f ∈ polynomialSpace n (d + d) := by
  unfold specialFrameGamma2
  apply (polynomialSpace n (d+d)).sub_mem
  · exact (polynomialSpace n (d+d)).smul_mem (1/2 : ℝ)
      (specialFrameSumSquares_mem_polynomialSpace _ (specialFrameGamma_mem_polynomialSpace f hf))
  · apply (polynomialSpace n (d+d)).sum_mem
    intro i _
    exact polynomialSpace_mul_mem _ _
      (specialFrameDeriv_mem_polynomialSpace (SkewOrthonormalBasis.basis n i) f hf)
      (specialFrameDeriv_mem_polynomialSpace (SkewOrthonormalBasis.basis n i) _
        (specialFrameSumSquares_mem_polynomialSpace f hf))

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialGamma
