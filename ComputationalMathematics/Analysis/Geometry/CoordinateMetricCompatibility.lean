import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantDerivative
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Actual variable-field metric compatibility in coordinates

The literal pairing W(q) dot G(q)Z(q)
is differentiated by the actual scalar sum/product rules and actual component
derivatives. The actual Koszul identity for fderiv G supplies the two connection
corrections. There is no desired pairing derivative or connection profile
hypothesis. Smooth output and manifold atlas gluing remain separate obligations.
All finite index types, including the empty type, are included. No norm or
global instance is changed.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateMetricCompatibility

open CoordinateKoszul CoordinateMetricDerivative CoordinateCovariantDerivative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem triple_product_derivative
    (f g h : CoordinateVector ι → ℝ) (p u : CoordinateVector ι)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hh : DifferentiableAt ℝ h p) :
    fderiv ℝ (fun q => f q * g q * h q) p u =
      fderiv ℝ f p u * g p * h p + f p * fderiv ℝ g p u * h p +
        f p * g p * fderiv ℝ h p u := by
  rw [fderiv_fun_mul (c := fun q => f q * g q) (d := h) (hf.mul hg) hh]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- Actual product rule for the variable matrix metric and two genuine
variable fields, with all three actual derivative contributions. -/
theorem metric_pairing_derivative
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W Z : CoordinateVector ι → CoordinateVector ι) (p u : CoordinateVector ι)
    (hG : DifferentiableAt ℝ G p) (hW : DifferentiableAt ℝ W p)
    (hZ : DifferentiableAt ℝ Z p) :
    fderiv ℝ (fun q => W q ⬝ᵥ (G q *ᵥ Z q)) p u =
      fderiv ℝ W p u ⬝ᵥ (G p *ᵥ Z p) +
        W p ⬝ᵥ ((fderiv ℝ G p u) *ᵥ Z p) +
        W p ⬝ᵥ (G p *ᵥ fderiv ℝ Z p u) := by
  have hWc (i : ι) := hasFDerivAt_pi'.mp hW.hasFDerivAt i
  have hZc (j : ι) := hasFDerivAt_pi'.mp hZ.hasFDerivAt j
  have hGr (i : ι) := hasFDerivAt_pi'.mp hG.hasFDerivAt i
  have hGc (i j : ι) := hasFDerivAt_pi'.mp (hGr i) j
  have hd (i j : ι) : DifferentiableAt ℝ (fun q => W q i * G q i j * Z q j) p :=
    ((hWc i).differentiableAt.mul (hGc i j).differentiableAt).mul (hZc j).differentiableAt
  have heach (i j : ι) :
      fderiv ℝ (fun q => W q i * G q i j * Z q j) p u =
        (fderiv ℝ W p u) i * G p i j * Z p j +
          W p i * (fderiv ℝ G p u) i j * Z p j +
          W p i * G p i j * (fderiv ℝ Z p u) j := by
    rw [triple_product_derivative _ _ _ p u
      (hWc i).differentiableAt (hGc i j).differentiableAt (hZc j).differentiableAt,
      (hWc i).fderiv, (hGc i j).fderiv, (hZc j).fderiv]
    rfl
  have hfun : (fun q => W q ⬝ᵥ (G q *ᵥ Z q)) =
      (fun q => ∑ i, ∑ j, W q i * G q i j * Z q j) := by
    funext q
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  calc
    _ = ∑ i, ∑ j, fderiv ℝ (fun q => W q i * G q i j * Z q j) p u := by
      rw [hfun, fderiv_fun_sum
        (fun i _ => DifferentiableAt.fun_sum (fun j _ => hd i j))]
      simp only [sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [fderiv_fun_sum (fun j _ => hd i j)]
      simp only [sum_apply]
    _ = ∑ i, ∑ j,
        ((fderiv ℝ W p u) i * G p i j * Z p j +
          W p i * (fderiv ℝ G p u) i j * Z p j +
          W p i * G p i j * (fderiv ℝ Z p u) j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact heach i j
    _ = _ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]

/-- Full variable-field compatibility for the actual coordinate operator and
actual variable metric, derived from real product rule plus actual Koszul. -/
theorem covariantDerivative_metric_compatible
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U W Z : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hp : (G p).PosDef) (hG : DifferentiableAt ℝ G p)
    (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm)
    (hW : DifferentiableAt ℝ W p) (hZ : DifferentiableAt ℝ Z p) :
    fderiv ℝ (fun q => W q ⬝ᵥ (G q *ᵥ Z q)) p (U p) =
      covariantDerivative G U W p ⬝ᵥ (G p *ᵥ Z p) +
        W p ⬝ᵥ (G p *ᵥ covariantDerivative G U Z p) := by
  have hΓ := coordinateCoefficient_metric_compatibility G p hp hG hS (U p) (W p) (Z p)
  rw [metricDerivative_apply] at hΓ
  rw [metric_pairing_derivative G W Z p (U p) hG hW hZ]
  simp only [covariantDerivative, add_dotProduct, Matrix.mulVec_add, dotProduct_add]
  linarith

end NumStability.Analysis.Geometry.CoordinateMetricCompatibility
