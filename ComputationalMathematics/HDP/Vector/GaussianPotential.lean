import ComputationalMathematics.HDP.Vector.GaussianDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Canonical half-quadratic Gaussian potential

The prescribed normalizing constant identifies the radial standard Gaussian
density as exp(-U), including dimension zero. The resulting potential has an
integrable density of mass one and gives the actual standard Gaussian law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Vector.GaussianPotential

/-- The Gaussian normalizing constant in every finite dimension. -/
def normalizingConstant (n : ℕ) : ℝ := (n : ℝ) / 2 * Real.log (2 * Real.pi)

/-- The canonical half-quadratic standard Gaussian potential. -/
def potential (n : ℕ) (x : GaussianDensity.E n) : ℝ :=
  ‖x‖ ^ 2 / 2 + normalizingConstant n

/-- The radial normalization factor is the exponential of the negative constant. -/
theorem normalizingFactor_eq_exp_neg_constant (n : ℕ) :
    NumStability.HDP.Vector.GaussianDensity.normalizingFactor n =
      Real.exp (-normalizingConstant n) := by
  unfold NumStability.HDP.Vector.GaussianDensity.normalizingFactor
  change (2 * Real.pi) ^ (-(n : ℝ) / 2) = Real.exp (-normalizingConstant n)
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  unfold normalizingConstant
  ring

/-- The standard Gaussian density is the exponential of the negative potential. -/
theorem density_eq_exp_neg_potential (n : ℕ)
    (x : NumStability.HDP.Vector.GaussianDensity.E n) :
    NumStability.HDP.Vector.GaussianDensity.density n x =
      Real.exp (-potential n x) := by
  rw [NumStability.HDP.Vector.GaussianDensity.density,
    NumStability.HDP.Vector.GaussianDensity.kernel, normalizingFactor_eq_exp_neg_constant,
    ← Real.exp_add]
  congr 1
  unfold potential
  ring

/-- The potential density integrates to one, including in dimension zero. -/
theorem integral_exp_neg_potential (n : ℕ) :
    (∫ x : NumStability.HDP.Vector.GaussianDensity.E n,
      Real.exp (-potential n x) ∂MeasureTheory.volume) = 1 := by
  let := NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_isProbabilityMeasure n
  have h := NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_real_set n
    Set.univ MeasurableSet.univ
  simp only [MeasureTheory.probReal_univ, MeasureTheory.setIntegral_univ] at h
  calc
    _ = ∫ x : NumStability.HDP.Vector.GaussianDensity.E n,
        NumStability.HDP.Vector.GaussianDensity.density n x ∂MeasureTheory.volume := by
      congr 1
      funext x
      exact (density_eq_exp_neg_potential n x).symm
    _ = 1 := by
      change (∫ x : NumStability.HDP.Vector.GaussianDensity.E n,
        NumStability.HDP.Vector.GaussianDensity.normalizingFactor n *
          NumStability.HDP.Vector.GaussianDensity.kernel n x ∂MeasureTheory.volume) = 1
      rw [MeasureTheory.integral_const_mul]
      exact h.symm

/-- The exponential of the negative potential is integrable. -/
theorem integrable_exp_neg_potential (n : ℕ) :
    Integrable (fun x : GaussianDensity.E n => Real.exp (-potential n x)) volume := by
  have hfun : GaussianDensity.density n =
      (fun x => Real.exp (-potential n x)) := funext (density_eq_exp_neg_potential n)
  rw [← hfun]
  exact GaussianDensity.integrable_density n

/-- The canonical potential gives the actual Gaussian density law. -/
theorem gaussian_eq_withDensity_exp_neg_potential (n : ℕ) :
    NumStability.standardGaussianEuclideanMeasure n =
      (volume : Measure (GaussianDensity.E n)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-potential n x))) := by
  simpa only [density_eq_exp_neg_potential] using
    GaussianDensity.euclideanGaussian_eq_withDensity n

end NumStability.HDP.Vector.GaussianPotential
