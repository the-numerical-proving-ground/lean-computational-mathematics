import ComputationalMathematics.HDP.Probability.FiniteGaussianDensity
import ComputationalMathematics.HDP.Vector.Gaussian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Radial density of the standard Euclidean Gaussian measure

The canonical finite product Gaussian law has density
`(2π)^(-n/2) * exp(-‖x‖²/2)` against Euclidean volume. Transport through the
volume-preserving coordinate equivalence gives the exact density identity,
normalization, integrability and Borel event formulas, including dimension zero.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace NumStability.HDP.Vector.GaussianDensity

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The normalizing factor `(2π)^(-n/2)` of the standard Gaussian density on `ℝⁿ`. -/
def normalizingFactor (n : ℕ) : ℝ := Real.rpow (2 * Real.pi) (-(n : ℝ) / 2)
/-- The unnormalized Gaussian kernel `exp (-‖x‖² / 2)`. -/
def kernel (n : ℕ) (x : E n) : ℝ := Real.exp (-(‖x‖ ^ 2) / 2)
/-- The standard Gaussian density on `ℝⁿ`. -/
def density (n : ℕ) (x : E n) : ℝ := normalizingFactor n * kernel n x

theorem normalizingFactor_pos (n : ℕ) : 0 < normalizingFactor n := by
  exact Real.rpow_pos_of_pos (by positivity) _

theorem normalizingFactor_eq_sqrt_power (n : ℕ) :
    normalizingFactor n = (Real.sqrt (2 * Real.pi))⁻¹ ^ n := by
  unfold normalizingFactor
  change (2 * Real.pi) ^ (-(n : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  have hbase : 0 ≤ 2 * Real.pi := by positivity
  rw [show -(n : ℝ) / 2 = -(1 / 2 * (n : ℝ)) by ring,
    Real.rpow_neg hbase, Real.rpow_mul_natCast hbase,
    ← Real.sqrt_eq_rpow, inv_pow]

theorem density_eq_product (n : ℕ) (x : E n) :
    density n x = ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by
  rw [NumStability.HDP.Vector.Gaussian.standardGaussianProductDensity_eq]
  unfold density kernel
  rw [normalizingFactor_eq_sqrt_power]
  congr 2
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem continuous_density (n : ℕ) : Continuous (density n) := by
  unfold density kernel
  fun_prop

theorem density_nonneg (n : ℕ) (x : E n) : 0 ≤ density n x := by
  exact mul_nonneg (normalizingFactor_pos n).le (Real.exp_pos _).le

/-- Actual standard product Gaussian law, via the public finite-density API. -/
theorem productGaussian_eq_withDensity (n : ℕ) :
    NumStability.standardGaussianVectorMeasure n =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (x i))) := by
  simpa only [NumStability.standardGaussianVectorMeasure,
    NumStability.HDP.Probability.vectorGaussianLikelihood, volume_pi] using
    NumStability.HDP.Probability.pi_gaussianReal_eq_withDensity
      (fun _ : Fin n => (0 : ℝ)) (fun _ => (1 : ℝ≥0)) (by simp)

/-- Generic change of density through a genuine measurable equivalence. -/
theorem map_withDensity_measurableEquiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  symm
  simpa [Function.comp_def] using
    (setLIntegral_map (μ := μ) hs (hf.comp e.symm.measurable) e.measurable)

/-- The exact radial density of the actual Euclidean product Gaussian law. -/
theorem euclideanGaussian_eq_withDensity (n : ℕ) :
    NumStability.standardGaussianEuclideanMeasure n =
      (volume : Measure (E n)).withDensity (fun x => ENNReal.ofReal (density n x)) := by
  let e : (Fin n → ℝ) ≃ᵐ E n := MeasurableEquiv.toLp 2 _
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (x i))
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hmap : Measure.map e (volume : Measure (Fin n → ℝ)) =
      (volume : Measure (E n)) := (PiLp.volume_preserving_toLp (Fin n)).map_eq
  unfold NumStability.standardGaussianEuclideanMeasure
  rw [productGaussian_eq_withDensity]
  change Measure.map e ((volume : Measure (Fin n → ℝ)).withDensity f) = _
  rw [map_withDensity_measurableEquiv e volume f hf, hmap]
  congr 1
  funext x
  rw [density_eq_product]
  rfl

/-- Integrability comes from actual scalar Gaussian PDFs and finite products. -/
theorem integrable_density (n : ℕ) : Integrable (density n) (volume : Measure (E n)) := by
  have hprod : Integrable
      (fun x : Fin n → ℝ => ∏ i : Fin n, gaussianPDFReal 0 1 (x i)) volume := by
    simpa only [volume_pi] using
      Integrable.fintype_prod (fun _ : Fin n => integrable_gaussianPDFReal 0 1)
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  simpa only [Function.comp_def, density_eq_product] using hprod

/-- Exact unnormalized radial Gaussian kernel, including the empty index. -/
theorem integrable_kernel (n : ℕ) : Integrable (kernel n) (volume : Measure (E n)) := by
  have h := integrable_density n
  unfold density at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (normalizingFactor_pos n).ne')
    (kernel n)).mp h

theorem euclideanGaussian_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (NumStability.standardGaussianEuclideanMeasure n) := by
  unfold NumStability.standardGaussianEuclideanMeasure
  infer_instance

/-- Borel set formula with its exact finite real integral. -/
theorem euclideanGaussian_real_set (n : ℕ) (A : Set (E n)) (hA : MeasurableSet A) :
    (NumStability.standardGaussianEuclideanMeasure n).real A =
      normalizingFactor n * ∫ x in A, kernel n x ∂volume := by
  calc
    (NumStability.standardGaussianEuclideanMeasure n).real A =
        ∫ x in A, density n x ∂volume := by
      rw [measureReal_def, euclideanGaussian_eq_withDensity, withDensity_apply _ hA]
      exact (integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ (density_nonneg n)) (integrable_density n).restrict.aestronglyMeasurable).symm
    _ = _ := integral_const_mul (normalizingFactor n) (kernel n)

/-- Every actual Gaussian realization has the same Borel-set probability. -/
theorem hasLaw_real_preimage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Ω → E n) (hX : Measurable X)
    (hLaw : HasLaw X (NumStability.standardGaussianEuclideanMeasure n) P)
    (A : Set (E n)) (hA : MeasurableSet A) :
    P.real (X ⁻¹' A) = normalizingFactor n * ∫ x in A, kernel n x ∂volume := by
  calc
    P.real (X ⁻¹' A) = (P.map X).real A := (map_measureReal_apply hX hA).symm
    _ = (NumStability.standardGaussianEuclideanMeasure n).real A := by rw [hLaw.map_eq]
    _ = _ := euclideanGaussian_real_set n A hA

end NumStability.HDP.Vector.GaussianDensity
