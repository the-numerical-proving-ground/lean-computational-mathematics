import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatCompatibility
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFrameInvariance

/-!
# Compatibility of bounded-degree polynomial frame flows

The original polynomialSpace images are nested by degree. Their actual finite
power-series flows use the proved finite-dimensionality and actual operator
invariance. The finite-flow uniqueness theorem proves that equal underlying
initial smooth functions give equal flows at nonnegative times, independently
of the chosen degree bounds. In particular, inclusion in a larger degree space
does not change the actual flow or its continuous-function values.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatCompatibility
open OrthogonalLinearization OrthogonalFixedSkew Frobenius
  OrthogonalFrameScalarCalculus OrthogonalPolynomialFunctions
  OrthogonalPolynomialFrameInvariance OrthogonalFiniteSmoothHeat OrthogonalFiniteHeatCompatibility
/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- The original actual polynomial image spaces are nested by degree. -/
theorem polynomialSpace_mono {n d e : ℕ} (hde : d ≤ e) : polynomialSpace n d ≤ polynomialSpace n e := by
  intro f hf
  rcases Submodule.mem_map.mp hf with ⟨p, hp, hpf⟩
  refine Submodule.mem_map.mpr ⟨p, ?_, hpf⟩
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    (((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp).trans hde)

/-- Actual invariance supplies the ordinary restricted-generator premise. -/
abbrev polynomialStable (n d : ℕ) :
    ∀ f ∈ polynomialSpace n d, specialFrameSumSquares f ∈ polynomialSpace n d :=
  fun f hf => specialFrameSumSquares_mem_polynomialSpace f hf

/-- The actual finite-dimensional power-series flow on the actual degree image. -/
def polynomialFlow (n d : ℕ) (t : ℝ) (f : polynomialSpace n d) : polynomialSpace n d :=
  exponentialFlow (polynomialSpace n d) (polynomialStable n d) t f

/-- Equal actual smooth initial functions give equal actual polynomial flows,
independently of their chosen degree bounds. -/
theorem polynomialFlow_eq_of_initial_eq (n d e : ℕ)
    (f : polynomialSpace n d) (g : polynomialSpace n e) (hinit : f.val = g.val)
    (t : ℝ) (ht : 0 ≤ t) : (polynomialFlow n d t f).val = (polynomialFlow n e t g).val :=
  exponentialFlow_eq_of_initial_eq (polynomialSpace n d) (polynomialSpace n e)
    (polynomialStable n d) (polynomialStable n e) f g hinit t ht

/-- Inclusion in a larger degree space does not change the actual polynomial flow. -/
theorem polynomialFlow_nested (n d e : ℕ) (hde : d ≤ e) (f : polynomialSpace n d)
    (t : ℝ) (ht : 0 ≤ t) :
    (polynomialFlow n d t f).val =
      (polynomialFlow n e t (Submodule.inclusion (polynomialSpace_mono hde) f)).val :=
  polynomialFlow_eq_of_initial_eq n d e f
    (Submodule.inclusion (polynomialSpace_mono hde) f) rfl t ht

/-- Actual continuous-function values of polynomial flows are degree-independent. -/
theorem continuousInclusion_polynomialFlow_eq (n d e : ℕ)
    (f : polynomialSpace n d) (g : polynomialSpace n e) (hinit : f.val = g.val)
    (t : ℝ) (ht : 0 ≤ t) :
    continuousInclusion (polynomialSpace n d) (polynomialFlow n d t f) =
      continuousInclusion (polynomialSpace n e) (polynomialFlow n e t g) :=
  continuousInclusion_exponentialFlow_eq (polynomialSpace n d) (polynomialSpace n e)
    (polynomialStable n d) (polynomialStable n e) f g hinit t ht

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatCompatibility
