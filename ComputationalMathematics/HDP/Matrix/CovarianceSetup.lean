import ComputationalMathematics.HDP.Matrix.CovarianceEstimation
import ComputationalMathematics.HDP.Vector.Covariance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
# Finite second moments and empirical coordinates

Finite Euclidean second moments give genuine vector, outer and centered-outer
expectations. Population and empirical coordinate formulas use the uncentered
second moment and exact sample normalization. Zero-mean identification adds
no statistical guarantee or sampling-law requirement.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.CovarianceSetup
open NumStability
open RankOneSamples CenteredRankOneVariance
open NumStability.MatrixBernsteinGeneralLaw

/-- The real normed space structure on real square matrices for the entrywise sup norm. -/
local instance realMatrixNormedSpace {n : ℕ} : NormedSpace ℝ (Mat n) := Matrix.normedSpace
/-- The Borel σ-algebra on real square matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- Finite vector second moment supplies finite vector, outer and centered-outer
expectations, the coordinate integral formula, and the zero-mean identification.
This helper contains no independence, boundedness or statistical guarantee. -/
theorem finite_second_moment_setup_data {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Vec n) (hm : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P) :
    let mean : Vec n := ∫ ω, X ω ∂P
    Integrable X P ∧
    Integrable (fun ω => outer (X ω)) P ∧
    Integrable (fun ω => outer (X ω - mean)) P ∧
    (∀ j k, meanOuter P X j k = (∫ ω, X ω j * X ω k ∂P)) ∧
    (mean = 0 → meanOuter P X = (∫ ω, outer (X ω - mean) ∂P)) := by
  let mean : Vec n := ∫ ω, X ω ∂P
  have hLp : MemLp X 2 P :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 h2
  have hXi : Integrable X P := hLp.integrable (by norm_num)
  have hOuter : Integrable (fun ω => outer (X ω)) P :=
    (CovarianceEstimation.population_moment_data P X hm h2).1
  have hmY : Measurable (fun ω => X ω - mean) := hm.sub measurable_const
  have hConst : MemLp (fun _ : Ω => mean) 2 P := memLp_const mean
  have hYLp : MemLp (fun ω => X ω - mean) 2 P := by
    simpa only [Pi.sub_apply] using! hLp.sub hConst
  have hY2 : Integrable (fun ω => ‖X ω - mean‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hmY.aestronglyMeasurable).1 hYLp
  have hCenteredOuter : Integrable (fun ω => outer (X ω - mean)) P :=
    (CovarianceEstimation.population_moment_data P (fun ω => X ω - mean) hmY hY2).1
  have hEntries (j k : Fin n) : meanOuter P X j k =
      (∫ ω, X ω j * X ω k ∂P) := by
    simpa only [meanOuter, outer, Matrix.vecMulVec_apply] using
      integral_real_matrix_apply hOuter j k
  have hZero : mean = 0 → meanOuter P X = (∫ ω, outer (X ω - mean) ∂P) := by
    intro hmean
    simp only [hmean, sub_zero, meanOuter]
  exact ⟨hXi, hOuter, hCenteredOuter, hEntries, hZero⟩

/-- Exact pointwise coordinates of the uncentered empirical matrix.
This algebraic helper permits all finite dimensions/sample sizes, including0.
A Source alias can retain its positive-index binders independently. -/
theorem empirical_outer_apply {n m : ℕ} (observations : Fin m → Vec n)
    (j k : Fin n) :
    ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (observations i))) j k =
      (m : ℝ)⁻¹ * (∑ i : Fin m, observations i j * observations i k) := by
  simp only [Matrix.smul_apply, Matrix.sum_apply, outer, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Optional genuine covariance-object bridge. Covariance is the existing
coordinatewise scalar covariance matrix; no new author definition is asserted. -/
theorem covarianceMatrix_eq_meanOuter_of_mean_zero {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Vec n) (hm : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (hzero : (∫ ω, X ω ∂P) = 0) :
    NumStability.HDP.Vector.Covariance.covarianceMatrix P (fun i ω => X ω i) =
      meanOuter P X := by
  have hLp : MemLp X 2 P :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 h2
  have hXi : Integrable X P := hLp.integrable (by norm_num)
  have hOuter : Integrable (fun ω => outer (X ω)) P :=
    (CovarianceEstimation.population_moment_data P X hm h2).1
  have hCoord (i : Fin n) : MemLp (fun ω => X ω i) 2 P :=
    hLp.continuousLinearMap_comp
      (PiLp.proj 2 (fun _ : Fin n => ℝ) i : Vec n →L[ℝ] ℝ)
  have hMean : NumStability.HDP.Vector.Covariance.meanVector P (fun i ω => X ω i) = 0 := by
    funext i
    change (∫ ω, X ω i ∂P) = 0
    have hp := (PiLp.proj 2 (fun _ : Fin n => ℝ) i : Vec n →L[ℝ] ℝ).integral_comp_comm hXi
    change (∫ ω, X ω i ∂P) = (∫ ω, X ω ∂P) i at hp
    rw [hzero] at hp
    simpa using hp
  calc
    NumStability.HDP.Vector.Covariance.covarianceMatrix P (fun i ω => X ω i) =
        NumStability.HDP.Vector.Covariance.secondMomentMatrix P (fun i ω => X ω i) :=
      NumStability.HDP.Vector.Covariance.covarianceMatrix_eq_secondMomentMatrix
        (fun i ω => X ω i) hCoord hMean
    _ = meanOuter P X := (meanOuter_eq_secondMomentMatrix P X hOuter).symm

/-- Complete Source-free data package for the two definitions and conditional
zero-mean identification. It asserts no PSD, unbiasedness, LLN or error bound. -/
theorem covariance_setup_data {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Vec n) (hm : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P) :
    let mean : Vec n := ∫ ω, X ω ∂P
    let Sigma : Mat n := meanOuter P X
    Integrable X P ∧
    Integrable (fun ω => outer (X ω)) P ∧
    Integrable (fun ω => outer (X ω - mean)) P ∧
    (∀ j k, Sigma j k = (∫ ω, X ω j * X ω k ∂P)) ∧
    (mean = 0 → Sigma = (∫ ω, outer (X ω - mean) ∂P)) ∧
    ∀ m : ℕ, ∀ observations : Fin m → Vec n,
      let Sigma_m : Mat n := (m : ℝ)⁻¹ • (∑ i : Fin m, outer (observations i))
      ∀ j k, Sigma_m j k = (m : ℝ)⁻¹ *
        (∑ i : Fin m, observations i j * observations i k) := by
  obtain ⟨hXi, hOuter, hCentered, hEntries, hZero⟩ :=
    finite_second_moment_setup_data P X hm h2
  refine ⟨hXi, hOuter, hCentered, hEntries, hZero, ?_⟩
  intro m observations
  dsimp only
  intro j k
  exact empirical_outer_apply observations j k

end NumStability.HDP.Matrix.CovarianceSetup
