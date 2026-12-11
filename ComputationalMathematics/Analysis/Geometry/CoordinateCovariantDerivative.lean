import ComputationalMathematics.Analysis.Geometry.CoordinateMetricDerivative
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel

/-!
# Actual local coordinate covariant-derivative operator and algebraic laws

The operator uses the ACTUAL derivative of
the differentiated field and the coefficient already constructed from the
ACTUAL derivative of the matrix metric. First-slot function linearity and
second-slot additivity/Leibniz are proved with genuine differentiability where
needed. Torsion is the actual builtin Lie bracket, with metric-derived
coefficient symmetry as a conclusion. Output regularity, full metric
compatibility, actual atlas transport/gluing and the general manifold
SmoothConnection/Levi-Civita theorem remain later obligations. No connection
profile, new norm or global instance is supplied. Empty model dimension remains
included.
-/
noncomputable section
set_option autoImplicit false
open Set Filter VectorField
open scoped Topology Manifold BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateCovariantDerivative

open CoordinateKoszul CoordinateMetricDerivative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual coordinate operator, using actual derivatives of W and G. -/
def covariantDerivative (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) : CoordinateVector ι :=
  fderiv ℝ W p (U p) + coordinateCoefficient G p (U p) (W p)

/-- First-slot additivity requires no differentiability of either first field. -/
theorem covariantDerivative_add_left (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U V W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) :
    covariantDerivative G (U + V) W p =
      covariantDerivative G U W p + covariantDerivative G V W p := by
  simp only [covariantDerivative, Pi.add_apply, map_add, LinearMap.add_apply]
  abel

/-- Actual function linearity in the first slot, pointwise for arbitrary fields. -/
theorem covariantDerivative_smul_function_left (G : CoordinateVector ι → Matrix ι ι ℝ)
    (a : CoordinateVector ι → ℝ) (U W : CoordinateVector ι → CoordinateVector ι)
    (p : CoordinateVector ι) :
    covariantDerivative G (fun q => a q • U q) W p = a p • covariantDerivative G U W p := by
  simp only [covariantDerivative, map_smul, LinearMap.smul_apply, smul_add]

/-- Second-slot additivity follows from the actual derivative sum rule. -/
theorem covariantDerivative_add_right (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U W Z : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hW : DifferentiableAt ℝ W p) (hZ : DifferentiableAt ℝ Z p) :
    covariantDerivative G U (W + Z) p =
      covariantDerivative G U W p + covariantDerivative G U Z p := by
  simp only [covariantDerivative, fderiv_add hW hZ, add_apply,
    Pi.add_apply, map_add]
  abel

/-- Genuine scalar-field Leibniz, with the ACTUAL derivative of a. -/
theorem covariantDerivative_leibniz (G : CoordinateVector ι → Matrix ι ι ℝ)
    (a : CoordinateVector ι → ℝ) (U W : CoordinateVector ι → CoordinateVector ι)
    (p : CoordinateVector ι) (ha : DifferentiableAt ℝ a p) (hW : DifferentiableAt ℝ W p) :
    covariantDerivative G U (fun q => a q • W q) p =
      a p • covariantDerivative G U W p + (fderiv ℝ a p (U p)) • W p := by
  simp only [covariantDerivative, fderiv_fun_smul ha hW,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, smul_add]
  abel

/-- The actual normed-space Lie bracket is the torsion difference, because
the coefficient symmetry was derived from the ACTUAL metric derivative. -/
theorem covariantDerivative_torsion (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hG : DifferentiableAt ℝ G p) (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) :
    covariantDerivative G U W p - covariantDerivative G W U p = VectorField.lieBracket ℝ U W p := by
  rw [covariantDerivative, covariantDerivative, VectorField.lieBracket,
    coordinateCoefficient_symmetric G p hG hS (U p) (W p)]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- This torsion identity is also bound to Mathlib's ACTUAL manifold bracket
on the self-model, without introducing a new bracket operation. -/
theorem covariantDerivative_torsion_mlieBracket (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hG : DifferentiableAt ℝ G p) (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) :
    covariantDerivative G U W p - covariantDerivative G W U p =
      mlieBracket (𝓘(ℝ, CoordinateVector ι)) U W p := by
  rw [covariantDerivative_torsion G U W p hG hS]
  have h := mlieBracketWithin_eq_lieBracketWithin
    (𝕜 := ℝ) (E := CoordinateVector ι) (V := U) (W := W) (s := univ)
  rw [mlieBracketWithin_univ, VectorField.lieBracketWithin_univ] at h
  exact congrArg (fun F : CoordinateVector ι → CoordinateVector ι => F p) h.symm

end NumStability.Analysis.Geometry.CoordinateCovariantDerivative
