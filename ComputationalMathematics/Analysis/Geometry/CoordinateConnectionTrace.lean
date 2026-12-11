import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantDerivative
import ComputationalMathematics.Analysis.InnerProductSpace.MetricDensityDerivative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Trace of the actual metric-derived coordinate connection

The trace is obtained by expanding the actual Koszul construction and cancelling
its first and third terms using inverse-metric symmetry. It is then identified
with the derivative of the actual square-root determinant density. Every finite
coordinate index, including empty, is retained. No connection-trace or density
identity is a hypothesis. This local identity alone is not a manifold divergence
or global integration-by-parts theorem.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped BigOperators Matrix Topology Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateConnectionTrace
open CoordinateKoszul CoordinateMetricDerivative CoordinateCovariantDerivative
open NumStability.Analysis.InnerProductSpace.MetricDensityDerivative
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual cancellation of the first and third Koszul terms. -/
theorem koszulGamma_trace (G : Matrix ι ι ℝ) (hG : G.IsSymm)
    (T : MetricDerivative ι) (hT : ∀ u v w, T u v w = T u w v)
    (v : CoordinateVector ι) :
    (∑ i, koszulGamma G T (Pi.single i 1) v i) =
      (1 / 2 : ℝ) * ∑ i, ∑ l, G⁻¹ i l * T v (Pi.single l 1) (Pi.single i 1) := by
  have hcancel :
      (∑ i, ∑ l, G⁻¹ i l * T (Pi.single i 1) v (Pi.single l 1)) =
      ∑ i, ∑ l, G⁻¹ i l * T (Pi.single l 1) (Pi.single i 1) v := by
    calc
      _ = ∑ i, ∑ l, G⁻¹ l i * T (Pi.single l 1) v (Pi.single i 1) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _hi
        apply Finset.sum_congr rfl
        intro l _hl
        rw [hG.inv.apply i l, hT (Pi.single l 1) v (Pi.single i 1)]
  have hmiddle :
      (∑ i, ∑ l, G⁻¹ i l * T v (Pi.single i 1) (Pi.single l 1)) =
      ∑ i, ∑ l, G⁻¹ i l * T v (Pi.single l 1) (Pi.single i 1) := by
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro l _hl
    rw [hT v (Pi.single i 1) (Pi.single l 1)]
  simp only [koszulGamma, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    koszulCovector, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [hcancel, hmiddle]
  ring

/-- The connection coefficient is built from the actual derivative of G. -/
theorem coordinateCoefficient_trace (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p v : CoordinateVector ι) (hG : DifferentiableAt ℝ G p)
    (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) :
    (∑ i, coordinateCoefficient G p (Pi.single i 1) v i) =
      (1 / 2 : ℝ) * Matrix.trace ((G p)⁻¹ * (fderiv ℝ G p v)) := by
  change (∑ i, koszulGamma (G p) (metricDerivative G p) (Pi.single i 1) v i) = _
  rw [koszulGamma_trace (G p) (hS.self_of_nhds)
    (metricDerivative G p) (metricDerivative_symm G p hG hS) v]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    metricDerivative_apply, single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The actual coordinate coefficient trace is the logarithmic density derivative. -/
theorem coordinateCoefficient_trace_density
    (G : CoordinateVector ι → Matrix ι ι ℝ) (p v : CoordinateVector ι)
    (hG : DifferentiableAt ℝ G p) (hpos : (G p).PosDef)
    (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) :
    (∑ i, coordinateCoefficient G p (Pi.single i 1) v i) =
      (Real.sqrt (G p).det)⁻¹ *
        fderiv ℝ (fun q => Real.sqrt (G q).det) p v := by
  rw [coordinateCoefficient_trace G p v hG hS,
    fderiv_sqrt_det_apply G p v hG hpos]
  have hρ : Real.sqrt (G p).det ≠ 0 := (Real.sqrt_pos.mpr hpos.det_pos).ne'
  field_simp

/-- Actual coordinate trace of the constructed covariant derivative. -/
theorem covariantDerivative_trace (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hG : DifferentiableAt ℝ G p) (hpos : (G p).PosDef)
    (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) :
    (∑ i, covariantDerivative G (fun _ => Pi.single i 1) W p i) =
      (∑ i, fderiv ℝ W p (Pi.single i 1) i) +
        (Real.sqrt (G p).det)⁻¹ *
          fderiv ℝ (fun q => Real.sqrt (G q).det) p (W p) := by
  simp only [covariantDerivative, Pi.add_apply, Finset.sum_add_distrib]
  rw [coordinateCoefficient_trace_density G p (W p) hG hpos hS]

/-- Product rule for the actual derivative of a scalar-weighted vector field,
with the genuine coordinate reconstruction of its rank-one trace term. -/
theorem fderiv_weighted_coordinate_trace
    (ρ : CoordinateVector ι → ℝ) (W : CoordinateVector ι → CoordinateVector ι)
    (p : CoordinateVector ι) (hρ : DifferentiableAt ℝ ρ p)
    (hW : DifferentiableAt ℝ W p) :
    (∑ i, fderiv ℝ (fun q => ρ q • W q) p (Pi.single i 1) i) =
      ρ p * (∑ i, fderiv ℝ W p (Pi.single i 1) i) + fderiv ℝ ρ p (W p) := by
  have hv : (∑ i, W p i • (Pi.single i 1 : CoordinateVector ι)) = W p := by
    ext j
    simp [Pi.single_apply]
  have hs : (∑ i, fderiv ℝ ρ p (Pi.single i 1) * W p i) = fderiv ℝ ρ p (W p) := by
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (fderiv ℝ ρ p) hv
  simp only [fderiv_fun_smul hρ hW, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs]

/-- The constructed connection has the literal weighted-coordinate divergence
formula for the actual metric density, with no supplied divergence identity. -/
theorem covariantDerivative_trace_weighted
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hG : DifferentiableAt ℝ G p) (hW : DifferentiableAt ℝ W p)
    (hpos : (G p).PosDef) (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) :
    (∑ i, covariantDerivative G (fun _ => Pi.single i 1) W p i) =
      (Real.sqrt (G p).det)⁻¹ *
        (∑ i, fderiv ℝ (fun q => Real.sqrt (G q).det • W q) p (Pi.single i 1) i) := by
  have hρ := (hasFDerivAt_sqrt_det_comp G (fderiv ℝ G p) p hG.hasFDerivAt hpos).differentiableAt
  rw [covariantDerivative_trace G W p hG hpos hS,
    fderiv_weighted_coordinate_trace (fun q => Real.sqrt (G q).det) W p hρ hW]
  have hρ0 : Real.sqrt (G p).det ≠ 0 := (Real.sqrt_pos.mpr hpos.det_pos).ne'
  field_simp

end NumStability.Analysis.Geometry.CoordinateConnectionTrace
