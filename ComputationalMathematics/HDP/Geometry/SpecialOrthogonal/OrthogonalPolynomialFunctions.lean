import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameScalarCalculus
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomial smooth functions on actual special orthogonal matrices

Smooth matrix coordinates for the existing SO atlas define an actual polynomial
evaluation algebra homomorphism. The images of bounded-total-degree polynomial
submodules are finite dimensional and contain constants; every such polynomial
function lies in one of these images. Coordinates determine actual group points,
including the singleton case in dimension zero. Operator stability and uniform
density are separate mathematical obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFunctions
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalSmoothInclusion
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The index pairs `(i, j)` of matrix entries, used as polynomial variables. -/
abbrev Variables (n : ℕ) := Fin n × Fin n
/-- The real-valued smooth functions on the special orthogonal group. -/
abbrev SmoothFunctions (n : ℕ) :=
  ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞

/-- The linear functional taking the `(i, j)` entry of a real `n × n` matrix. -/
def coordinateLinear {n : ℕ} (ij : Variables n) : Mat n →ₗ[ℝ] ℝ where
  toFun A := A ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `(i, j)` matrix-entry function on the special orthogonal group, as a smooth function. -/
def coordinate {n : ℕ} (ij : Variables n) : SmoothFunctions n :=
  ⟨fun A => A.val ij.1 ij.2,
    (coordinateLinear ij).toContinuousLinearMap.contDiff.contMDiff.comp
      (contMDiff_special_val n)⟩

@[simp] theorem coordinate_apply {n : ℕ} (ij : Variables n) (A : Frobenius.SpecialOrthogonal n) :
    coordinate ij A = A.val ij.1 ij.2 := rfl

/-- Genuine polynomial substitution into smooth matrix-coordinate functions. -/
def polynomialEval (n : ℕ) : MvPolynomial (Variables n) ℝ →ₐ[ℝ] SmoothFunctions n :=
  MvPolynomial.aeval coordinate

@[simp] theorem polynomialEval_X {n : ℕ} (ij : Variables n) :
    polynomialEval n (MvPolynomial.X ij) = coordinate ij := by
  simp [polynomialEval]

@[simp, nolint simpNF] theorem polynomialEval_C {n : ℕ} (c : ℝ) :
    polynomialEval n (MvPolynomial.C c) = algebraMap ℝ (SmoothFunctions n) c := by
  simp [polynomialEval]

/-- The actual finite-dimensional image, retaining all polynomial relations on SO. -/
def polynomialSpace (n d : ℕ) : Submodule ℝ (SmoothFunctions n) :=
  (MvPolynomial.restrictTotalDegree (Variables n) ℝ d).map (polynomialEval n).toLinearMap

theorem polynomialSpace_finiteDimensional (n d : ℕ) :
    FiniteDimensional ℝ (polynomialSpace n d) := by
  unfold polynomialSpace
  infer_instance

theorem polynomialSpace_contains_one (n d : ℕ) :
    (1 : SmoothFunctions n) ∈ polynomialSpace n d := by
  refine Submodule.mem_map.mpr ⟨1, ?_, ?_⟩
  · simp [MvPolynomial.mem_restrictTotalDegree]
  · exact map_one (polynomialEval n)

theorem polynomialSpace_contains_constants (n d : ℕ) (c : ℝ) :
    algebraMap ℝ (SmoothFunctions n) c ∈ polynomialSpace n d := by
  refine Submodule.mem_map.mpr ⟨MvPolynomial.C c, ?_, ?_⟩
  · simp [MvPolynomial.mem_restrictTotalDegree]
  · exact polynomialEval_C c

theorem polynomialEval_mem (n : ℕ) (p : MvPolynomial (Variables n) ℝ) :
    polynomialEval n p ∈ polynomialSpace n p.totalDegree := by
  refine Submodule.mem_map.mpr ⟨p, ?_, rfl⟩
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl

theorem coordinates_determine_point {n : ℕ} (A B : Frobenius.SpecialOrthogonal n)
    (h : ∀ ij : Variables n, coordinate ij A = coordinate ij B) : A = B := by
  apply Subtype.ext
  funext i j
  exact h (i,j)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFunctions
