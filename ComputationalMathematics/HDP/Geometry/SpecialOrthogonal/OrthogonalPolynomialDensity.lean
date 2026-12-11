import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFunctions
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusGeometry
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform density of actual polynomial functions on SO

The actual polynomial evaluation algebra maps to continuous functions for the
existing special orthogonal topology. Its coordinate functions separate group
points. Compactness and the real Stone-Weierstrass theorem give uniform density
and uniform approximation by actual bounded-total-degree smooth polynomial
functions in every natural dimension, including zero. These are approximation
results for function values.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialDensity
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalPolynomialFunctions Frobenius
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

/-- The literal underlying continuous function as an actual algebra map. -/
def smoothToContinuous (n : ℕ) : SmoothFunctions n →ₐ[ℝ] C(SpecialOrthogonal n, ℝ) where
  toFun f := ⟨f, f.contMDiff.continuous⟩
  map_zero' := by ext A; rfl
  map_one' := by ext A; rfl
  map_add' f g := by ext A; rfl
  map_mul' f g := by ext A; rfl
  commutes' c := by ext A; rfl

@[simp] theorem smoothToContinuous_apply {n : ℕ} (f : SmoothFunctions n) (A : SpecialOrthogonal n) :
    smoothToContinuous n f A = f A := rfl

/-- Actual polynomial evaluation into the actual continuous-function space. -/
def polynomialContinuousEval (n : ℕ) :
    MvPolynomial (Variables n) ℝ →ₐ[ℝ] C(SpecialOrthogonal n, ℝ) :=
  (smoothToContinuous n).comp (polynomialEval n)

@[simp] theorem polynomialContinuousEval_apply {n : ℕ}
    (p : MvPolynomial (Variables n) ℝ) (A : SpecialOrthogonal n) :
    polynomialContinuousEval n p A = polynomialEval n p A := rfl

@[simp, nolint simpNF] theorem polynomialContinuousEval_X {n : ℕ} (ij : Variables n) (A : SpecialOrthogonal n) :
    polynomialContinuousEval n (MvPolynomial.X ij) A = A.val ij.1 ij.2 := by
  change polynomialEval n (MvPolynomial.X ij) A = _
  rw [polynomialEval_X]
  rfl

/-- The actual polynomial image subalgebra, retaining all SO polynomial relations. -/
def polynomialAlgebra (n : ℕ) : Subalgebra ℝ C(SpecialOrthogonal n, ℝ) :=
  (polynomialContinuousEval n).range

theorem polynomialAlgebra_separatesPoints (n : ℕ) : (polynomialAlgebra n).SeparatesPoints := by
  classical
  intro A B hne
  have hcoord : ∃ ij : Variables n, coordinate ij A ≠ coordinate ij B := by
    by_contra! h
    exact hne (coordinates_determine_point A B h)
  obtain ⟨ij, hij⟩ := hcoord
  refine ⟨fun C => coordinate ij C, ?_, hij⟩
  refine ⟨polynomialContinuousEval n (MvPolynomial.X ij), ?_, ?_⟩
  · exact ⟨MvPolynomial.X ij, rfl⟩
  · funext C
    exact polynomialContinuousEval_X ij C

/-- Actual uniform closure of the polynomial image is all continuous functions. -/
theorem polynomialAlgebra_topologicalClosure (n : ℕ) :
    (polynomialAlgebra n).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (polynomialAlgebra n) (polynomialAlgebra_separatesPoints n)

/-- Genuine uniform approximation by an actual finite-degree smooth polynomial function. -/
theorem exists_polynomialSpace_uniform_approximation (n : ℕ)
    (f : SpecialOrthogonal n → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ (d : ℕ) (g : SmoothFunctions n), g ∈ polynomialSpace n d ∧
      ∀ A : SpecialOrthogonal n, |g A - f A| < ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polynomialAlgebra n) (polynomialAlgebra_separatesPoints n) f hf ε hε
  obtain ⟨p, hp⟩ := g.property
  refine ⟨p.totalDegree, polynomialEval n p, polynomialEval_mem n p, ?_⟩
  intro A
  have heval := congrArg (fun h : C(SpecialOrthogonal n, ℝ) => h A) hp
  change polynomialEval n p A = (g.val : SpecialOrthogonal n → ℝ) A at heval
  have hA := hg A
  rw [← heval] at hA
  simpa only [Real.norm_eq_abs] using hA

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialDensity
