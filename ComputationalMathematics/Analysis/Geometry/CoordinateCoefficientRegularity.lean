import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Actual smoothness of metric-derived coordinate coefficients and output

Smoothness of fderiv G is derived from the
actual smooth metric family on an actual open set. Matrix-inverse entries are
proved smooth from actual determinant/adjugate formulas and genuine positive
definiteness. Finite coordinate sums then give smooth actual Koszul coefficients
and smooth output of the actual covariant-derivative operator on smooth fields.
No derivative/connection regularity profile or new norm/instance is assumed.
All finite coordinate dimensions including zero are allowed. Actual manifold
chart transport and global packaging remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateCoefficientRegularity

open CoordinateKoszul CoordinateMetricDerivative CoordinateCovariantDerivative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem determinant_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι))
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun p => G p i j) S) :
    ContDiffOn ℝ ∞ (fun p => (G p).det) S := by
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ hσ
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro i hi
  exact hG (σ i) i

/-- Smoothness of the actual inverse-metric entries follows from literal
determinant/adjugate formulas and actual positive definiteness. -/
theorem inverse_metric_entry_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef) (i j : ι) :
    ContDiffOn ℝ ∞ (fun p => (G p)⁻¹ i j) S := by
  have he (r c : ι) : ContDiffOn ℝ ∞ (fun p => G p r c) S :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hG r) c
  have hdet := determinant_contDiffOn G S he
  have hdetinv := hdet.inv (fun p hp => (hpos p hp).det_pos.ne')
  have hadj : ContDiffOn ℝ ∞ (fun p => (G p).adjugate i j) S := by
    have hu := determinant_contDiffOn
      (fun p => (G p).updateRow j (Pi.single i (1 : ℝ))) S
      (by
        intro r c
        by_cases hr : r = j
        · simpa only [Matrix.updateRow_apply, hr, ite_true] using
            (contDiffOn_const (c := ((Pi.single i (1 : ℝ) : ι → ℝ) c)) :
              ContDiffOn ℝ ∞ (fun _ : CoordinateVector ι => ((Pi.single i (1 : ℝ) : ι → ℝ) c)) S)
        · simpa only [Matrix.updateRow_apply, hr, ite_false] using he r c)
    simpa only [Matrix.adjugate_apply] using hu
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using!
    hdetinv.mul hadj

/-- The actual derivative tensor, evaluated on actual smooth vector maps,
is smooth because actual fderiv G is smooth on the actual open domain. -/
theorem metricDerivative_eval_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (U V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S) (hW : ContDiffOn ℝ ∞ W S) :
    ContDiffOn ℝ ∞ (fun p => metricDerivative G p (U p) (V p) (W p)) S := by
  have hdG : ContDiffOn ℝ ∞ (fderiv ℝ G) S := hG.fderiv_of_isOpen hS (by simp)
  have hM : ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p (U p)) S := hdG.clm_apply hU
  have he (i j : ι) : ContDiffOn ℝ ∞
      (fun p => V p i * (fderiv ℝ G p (U p)) i j * W p j) S :=
    ((contDiffOn_pi.mp hV i).mul
      (contDiffOn_pi.mp (contDiffOn_pi.mp hM i) j)).mul (contDiffOn_pi.mp hW j)
  have hsum := ContDiffOn.sum (s := Finset.univ) (fun i _ =>
    ContDiffOn.sum (s := Finset.univ) (fun j _ => he i j))
  convert hsum using 1
  funext p
  rw [metricDerivative_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Actual coefficient evaluation is smooth, with no supplied coefficient
regularity hypothesis: both actual inverse G and actual DG were handled above. -/
theorem coordinateCoefficient_eval_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef)
    (U W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hW : ContDiffOn ℝ ∞ W S) :
    ContDiffOn ℝ ∞ (fun p => coordinateCoefficient G p (U p) (W p)) S := by
  have hc (l : ι) : ContDiffOn ℝ ∞
      (fun p => koszulCovector (metricDerivative G p) (U p) (W p) l) S := by
    exact ((metricDerivative_eval_contDiffOn G S hS hG U W
      (fun _ => (Pi.single l (1 : ℝ) : CoordinateVector ι)) hU hW contDiffOn_const).add
      (metricDerivative_eval_contDiffOn G S hS hG W U
        (fun _ => (Pi.single l (1 : ℝ) : CoordinateVector ι)) hW hU contDiffOn_const)).sub
      (metricDerivative_eval_contDiffOn G S hS hG
        (fun _ => (Pi.single l (1 : ℝ) : CoordinateVector ι)) U W contDiffOn_const hU hW)
  apply contDiffOn_pi.mpr
  intro i
  have hsum := ContDiffOn.sum (s := Finset.univ) (fun j _ =>
    (inverse_metric_entry_contDiffOn G S hG hpos i j).mul (hc j))
  have h := (contDiffOn_const (c := (1 / 2 : ℝ))).mul hsum
  simpa only [coordinateCoefficient, koszulBilinear, LinearMap.mk₂_apply, koszulGamma,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] using h

/-- The ACTUAL coordinate covariant derivative preserves smooth vector fields
on an actual smooth positive metric domain. This supplies output regularity,
while actual manifold atlas gluing remains to be proved. -/
theorem covariantDerivative_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef)
    (U W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hW : ContDiffOn ℝ ∞ W S) :
    ContDiffOn ℝ ∞ (covariantDerivative G U W) S := by
  have hdW : ContDiffOn ℝ ∞ (fderiv ℝ W) S := hW.fderiv_of_isOpen hS (by simp)
  exact (hdW.clm_apply hU).add (coordinateCoefficient_eval_contDiffOn G S hS hG hpos U W hU hW)

end NumStability.Analysis.Geometry.CoordinateCoefficientRegularity
