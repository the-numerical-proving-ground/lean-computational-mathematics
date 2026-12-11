import ComputationalMathematics.Analysis.Geometry.CoordinateCoefficientRegularity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Actual coordinate metric gradient

The covector is the actual Frechet derivative evaluated on the standard finite
basis. Raising it uses the actual inverse metric. Reconstruction proves metric
duality, positivity of gradient energy and exact vanishing equivalence. Smoothness
follows from actual derivative smoothness and the proved inverse-metric API.
Every finite index, including empty, is retained with the existing Pi norm.
No gradient or duality profile, tangent norm or global instance is supplied.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped BigOperators Matrix Topology ContDiff Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateMetricGradient
open CoordinateKoszul CoordinateCoefficientRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates of the actual differential, using the actual standard basis. -/
def differentialCoordinates (f : CoordinateVector ι → ℝ) (p : CoordinateVector ι) :
    CoordinateVector ι := fun i => fderiv ℝ f p (Pi.single i 1)

/-- The actual inverse metric raises the actual differential. -/
def metricGradient (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (p : CoordinateVector ι) : CoordinateVector ι :=
  (G p)⁻¹ *ᵥ differentialCoordinates f p

/-- Reconstruction from the finite basis proves the differential pairing. -/
theorem differentialCoordinates_pairing (f : CoordinateVector ι → ℝ)
    (p v : CoordinateVector ι) :
    differentialCoordinates f p ⬝ᵥ v = fderiv ℝ f p v := by
  have hv : (∑ i, v i • (Pi.single i 1 : CoordinateVector ι)) = v := by
    ext j
    simp [Pi.single_apply]
  simpa only [differentialCoordinates, dotProduct, map_sum, map_smul,
    smul_eq_mul, mul_comm] using congrArg (fderiv ℝ f p) hv

/-- Actual positive definiteness gives inverse-metric cancellation. -/
theorem metricGradient_metric_image (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (p : CoordinateVector ι) (hpos : (G p).PosDef) :
    G p *ᵥ metricGradient G f p = differentialCoordinates f p := by
  rw [metricGradient, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (G p) (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.one_mulVec]

/-- The constructed gradient has the true metric-dual pairing with every vector. -/
theorem metricGradient_pairing (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (p v : CoordinateVector ι) (hpos : (G p).PosDef) :
    metricGradient G f p ⬝ᵥ (G p *ᵥ v) = fderiv ℝ f p v := by
  have ht : (G p).transpose = G p := by
    ext i j
    simpa only [star_trivial] using! hpos.isHermitian.apply i j
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht,
    metricGradient_metric_image G f p hpos, differentialCoordinates_pairing]

/-- Gradient energy is genuinely nonnegative for the actual positive metric. -/
theorem metricGradient_energy_nonneg (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (p : CoordinateVector ι) (hpos : (G p).PosDef) :
    0 ≤ fderiv ℝ f p (metricGradient G f p) := by
  rw [← metricGradient_pairing G f p (metricGradient G f p) hpos]
  simpa only [star_trivial] using hpos.posSemidef.dotProduct_mulVec_nonneg (metricGradient G f p)

/-- Vanishing of the actual metric gradient is exactly vanishing of Df. -/
theorem metricGradient_eq_zero_iff (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (p : CoordinateVector ι) (hpos : (G p).PosDef) :
    metricGradient G f p = 0 ↔ fderiv ℝ f p = 0 := by
  constructor
  · intro h
    ext v
    have hv := metricGradient_pairing G f p v hpos
    simpa only [h, zero_dotProduct, zero_apply] using hv.symm
  · intro h
    have hz : differentialCoordinates f p = 0 := by
      ext i
      simp only [differentialCoordinates, h, zero_apply, Pi.zero_apply]
    rw [metricGradient, hz, Matrix.mulVec_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness follows from the actual inverse metric and actual Df. -/
theorem metricGradient_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (S : Set (CoordinateVector ι)) (hS : IsOpen S)
    (hG : ContDiffOn ℝ ∞ G S) (hf : ContDiffOn ℝ ∞ f S)
    (hpos : ∀ p ∈ S, (G p).PosDef) :
    ContDiffOn ℝ ∞ (metricGradient G f) S := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by simp)
  apply contDiffOn_pi.mpr
  intro i
  change ContDiffOn ℝ ∞ (fun p => ∑ j, (G p)⁻¹ i j * fderiv ℝ f p (Pi.single j 1)) S
  apply ContDiffOn.sum
  intro j _hj
  exact (inverse_metric_entry_contDiffOn G S hG hpos i j).mul
    (hd.clm_apply contDiffOn_const)

end NumStability.Analysis.Geometry.CoordinateMetricGradient
