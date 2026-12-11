import ComputationalMathematics.Analysis.Geometry.CoordinateMetricGradient
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Order.Compact

/-!
# Actual compact-coordinate product energy estimate

Actual scalar product derivatives
on the ORIGINAL finite Pi norm and actual compact cutoff bounds derive one
constant, independent of every later smooth v. All compact integrability is
derived from actual continuity and actual Haar local finiteness. There is no
Hilbert renorming of Pi, no supplied differential/energy/PDE/H1 bound, and no
positive-dimension exclusion. This elementary estimate is intended to combine
with the actual fixed-input mollified cutoff estimate and actual intrinsic
chart energy transport; no global approximation/lift is asserted here.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff BigOperators
namespace NumStability.Analysis.Geometry.CoordinateCutoffProductEnergy

open CoordinateKoszul CoordinateMetricGradient
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal ordinary differential obeys the actual product rule in the
existing coordinate-vector carrier and its ORIGINAL Pi norm. -/
theorem differentialCoordinates_mul (σ v : CoordinateVector ι → ℝ) {x : CoordinateVector ι}
    (hσ : DifferentiableAt ℝ σ x) (hv : DifferentiableAt ℝ v x) :
    differentialCoordinates (fun z => σ z * v z) x =
      σ x • differentialCoordinates v x + v x • differentialCoordinates σ x := by
  ext i
  change fderiv ℝ (fun z => σ z * v z) x (Pi.single i 1) =
    σ x * fderiv ℝ v x (Pi.single i 1) + v x * fderiv ℝ σ x (Pi.single i 1)
  rw [fderiv_fun_mul hσ hv]
  rfl

private theorem differential_continuous (σ : CoordinateVector ι → ℝ)
    (hσ : ContDiff ℝ ∞ σ) : Continuous (differentialCoordinates σ) := by
  exact continuous_pi (fun i => (hσ.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Actual smoothness and compactness supply one constant for ALL smooth
second factors. This includes empty coordinate indices and empty compact K;
there is no division by dimension, coordinate volume or cutoff mass. -/
theorem exists_compact_cutoff_product_energy_bound
    (μ : Measure (CoordinateVector ι)) [IsAddHaarMeasure μ]
    (K : Set (CoordinateVector ι)) (hK : IsCompact K)
    (σ : CoordinateVector ι → ℝ) (hσ : ContDiff ℝ ∞ σ) :
    ∃ A ≥ (0 : ℝ), ∀ v : CoordinateVector ι → ℝ, ContDiff ℝ ∞ v →
      IntegrableOn (fun z => ‖differentialCoordinates (fun y => σ y * v y) z‖ ^ 2) K μ ∧
      (∫ z in K, ‖differentialCoordinates (fun y => σ y * v y) z‖ ^ 2 ∂μ) ≤
        A * ((∫ z in K, ‖differentialCoordinates v z‖ ^ 2 ∂μ) + ∫ z in K, v z ^ 2 ∂μ) := by
  have hdσ := differential_continuous σ hσ
  obtain ⟨b, hb⟩ := hK.bddAbove_image
    ((hσ.continuous.abs.add hdσ.norm).continuousOn)
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have hbound (z : CoordinateVector ι) (hz : z ∈ K) :
      |σ z| ≤ B ∧ ‖differentialCoordinates σ z‖ ≤ B := by
    have h := (hb (mem_image_of_mem _ hz)).trans (le_max_left b 0)
    change |σ z| + ‖differentialCoordinates σ z‖ ≤ B at h
    constructor <;> linarith [abs_nonneg (σ z), norm_nonneg (differentialCoordinates σ z)]
  refine ⟨2 * B ^ 2, mul_nonneg (by norm_num) (sq_nonneg B), fun v hv => ?_⟩
  have hdv := differential_continuous v hv
  have hdprod := differential_continuous (fun z => σ z * v z) (hσ.mul hv)
  have hiProd : IntegrableOn (fun z => ‖differentialCoordinates (fun y => σ y * v y) z‖ ^ 2) K μ :=
    (hdprod.norm.pow 2).continuousOn.integrableOn_compact hK
  have hiV : IntegrableOn (fun z => ‖differentialCoordinates v z‖ ^ 2) K μ :=
    (hdv.norm.pow 2).continuousOn.integrableOn_compact hK
  have hi0 : IntegrableOn (fun z => v z ^ 2) K μ :=
    (hv.continuous.pow 2).continuousOn.integrableOn_compact hK
  refine ⟨hiProd, ?_⟩
  calc
    _ ≤ ∫ z in K, 2 * B ^ 2 * (‖differentialCoordinates v z‖ ^ 2 + v z ^ 2) ∂μ := by
      apply integral_mono_ae hiProd ((hiV.add hi0).const_mul (2 * B ^ 2))
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have hσz := (hbound z hz).1
      have hdz := (hbound z hz).2
      have hnorm : ‖differentialCoordinates (fun y => σ y * v y) z‖ ≤
          B * ‖differentialCoordinates v z‖ + B * |v z| := by
        rw [differentialCoordinates_mul σ v (hσ.differentiable (by simp) z)
          (hv.differentiable (by simp) z)]
        calc
          _ ≤ ‖σ z • differentialCoordinates v z‖ + ‖v z • differentialCoordinates σ z‖ :=
            norm_add_le _ _
          _ = |σ z| * ‖differentialCoordinates v z‖ + |v z| * ‖differentialCoordinates σ z‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ B * ‖differentialCoordinates v z‖ + |v z| * B :=
            add_le_add (mul_le_mul_of_nonneg_right hσz (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hdz (abs_nonneg _))
          _ = _ := by ring
      have hnonneg : 0 ≤ B * ‖differentialCoordinates v z‖ + B * |v z| :=
        add_nonneg (mul_nonneg hB (norm_nonneg _)) (mul_nonneg hB (abs_nonneg _))
      calc
        _ ≤ (B * ‖differentialCoordinates v z‖ + B * |v z|) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hnorm
        _ ≤ 2 * ((B * ‖differentialCoordinates v z‖) ^ 2 + (B * |v z|) ^ 2) := add_sq_le
        _ = _ := by
          simp only [Pi.add_apply]
          rw [mul_pow, mul_pow, sq_abs]
          ring
    _ = _ := by rw [integral_const_mul, integral_add hiV hi0]

end NumStability.Analysis.Geometry.CoordinateCutoffProductEnergy
