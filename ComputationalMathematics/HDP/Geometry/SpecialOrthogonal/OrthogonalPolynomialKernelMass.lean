import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelProbability
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarEnergy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual polynomial-kernel mass near the identity

The actual seed has a unique maximum at one. Compactness bounds it strictly
below one off any identity neighborhood. A higher seed-level set has positive
Haar mass, giving a geometric bound for the normalized outside mass and its
limit zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelMass
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialKernelGeometry OrthogonalPolynomialKernelFunctions
  OrthogonalPolynomialKernelProbability OrthogonalHaarEnergy
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n
local instance haarOpenPos (n : ℕ) : Measure.IsOpenPosMeasure (probabilityHaar n) :=
  probabilityHaar_isOpenPosMeasure n

theorem seed_continuous (n : ℕ) : Continuous (fun A : SpecialOrthogonal n => kernelSeed A) := by
  exact (smoothSeed n).contMDiff.continuous.congr fun A => smoothSeed_apply A

/-- The compact complement may be empty, including the singleton dimensions. -/
theorem seed_bound_off_identity_neighborhood {n : ℕ} {U : Set (SpecialOrthogonal n)}
    (hU : IsOpen U) (h1 : (1 : SpecialOrthogonal n) ∈ U) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ A ∈ Uᶜ, kernelSeed A ≤ q := by
  by_cases hne : Uᶜ.Nonempty
  · obtain ⟨A, hA, hmax⟩ := hU.isClosed_compl.isCompact.exists_isMaxOn hne
      (seed_continuous n).continuousOn
    refine ⟨kernelSeed A, le_trans (by norm_num) (kernelSeed_bounds A).1, ?_, ?_⟩
    · by_contra h
      have he : kernelSeed A = 1 := le_antisymm (kernelSeed_bounds A).2 (le_of_not_gt h)
      apply hA
      simpa only [(kernelSeed_eq_one_iff A).mp he] using h1
    · intro B hB
      exact hmax hB
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro A hA
    exact False.elim (hne ⟨A, hA⟩)

/-- The strict superlevel set `{A | r < kernelSeed A}` of the kernel seed. -/
def seedLevel (n : ℕ) (r : ℝ) : Set (SpecialOrthogonal n) := {A | r < kernelSeed A}

theorem seedLevel_real_mass_pos (n : ℕ) {r : ℝ} (hr : r < 1) :
    0 < (probabilityHaar n).real (seedLevel n r) := by
  have ho : IsOpen (seedLevel n r) := isOpen_lt continuous_const (seed_continuous n)
  have hn : (seedLevel n r).Nonempty := by
    refine ⟨1, ?_⟩
    change r < kernelSeed (1 : SpecialOrthogonal n)
    rw [(kernelSeed_eq_one_iff _).mpr rfl]
    exact hr
  exact ENNReal.toReal_pos (ne_of_gt (ho.measure_pos (probabilityHaar n) hn)) (by finiteness)

theorem normalizingConstant_ge_level (n m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (probabilityHaar n).real (seedLevel n r) * r ^ m ≤ normalizingConstant n m := by
  let V := seedLevel n r
  have hV : MeasurableSet V := (isOpen_lt continuous_const (seed_continuous n)).measurableSet
  calc
    _ = ∫ _ in V, r ^ m ∂probabilityHaar n := by simp [V, integral_const, smul_eq_mul]
    _ ≤ ∫ A in V, (smoothSeed n ^ m) A ∂probabilityHaar n := by
      apply setIntegral_mono_on (integrable_const _).integrableOn
        (smoothSeed_pow_integrable n m).integrableOn hV
      intro A hA
      rw [smoothSeed_pow_apply]
      exact pow_le_pow_left₀ hr (le_of_lt hA) m
    _ ≤ ∫ A, (smoothSeed n ^ m) A ∂probabilityHaar n :=
      setIntegral_le_integral (smoothSeed_pow_integrable n m)
        (ae_of_all _ fun A => (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) m).trans
          (smoothSeed_pow_bounds m A).1)
    _ = normalizingConstant n m := rfl

theorem outside_unnormalized_le {n : ℕ} (m : ℕ) {U : Set (SpecialOrthogonal n)}
    (hU : IsOpen U) {q : ℝ} (hq : 0 ≤ q) (hbound : ∀ A ∈ Uᶜ, kernelSeed A ≤ q) :
    (∫ A in Uᶜ, (smoothSeed n ^ m) A ∂probabilityHaar n) ≤ q ^ m := by
  calc
    _ ≤ ∫ _ in Uᶜ, q ^ m ∂probabilityHaar n := by
      apply setIntegral_mono_on (smoothSeed_pow_integrable n m).integrableOn
        (integrable_const _).integrableOn hU.measurableSet.compl
      intro A hA
      rw [smoothSeed_pow_apply]
      exact pow_le_pow_left₀ (by linarith [(kernelSeed_bounds A).1]) (hbound A hA) m
    _ = (probabilityHaar n).real Uᶜ * q ^ m := by simp [integral_const, smul_eq_mul]
    _ ≤ 1 * q ^ m := mul_le_mul_of_nonneg_right measureReal_le_one (pow_nonneg hq m)
    _ = q ^ m := one_mul _

theorem normalizedOutside_le {n : ℕ} (m : ℕ) {U : Set (SpecialOrthogonal n)}
    (hU : IsOpen U) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hr1 : r < 1)
    (hbound : ∀ A ∈ Uᶜ, kernelSeed A ≤ q) :
    (∫ A in Uᶜ, normalizedSeed n m A ∂probabilityHaar n) ≤
      ((probabilityHaar n).real (seedLevel n r))⁻¹ * (q / r) ^ m := by
  let c := (probabilityHaar n).real (seedLevel n r)
  have hc : 0 < c := seedLevel_real_mass_pos n hr1
  have hp : 0 < c * r ^ m := mul_pos hc (pow_pos hr m)
  have hZ := normalizingConstant_ge_level n m hr.le
  change (∫ A in Uᶜ, (normalizingConstant n m)⁻¹ * (smoothSeed n ^ m) A
    ∂probabilityHaar n) ≤ c⁻¹ * (q/r)^m
  rw [integral_const_mul]
  calc
    _ = (∫ A in Uᶜ, (smoothSeed n ^ m) A ∂probabilityHaar n) /
        normalizingConstant n m := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ q ^ m / normalizingConstant n m :=
      div_le_div_of_nonneg_right (outside_unnormalized_le m hU hq hbound)
        (normalizingConstant_pos n m).le
    _ ≤ q ^ m / (c * r ^ m) := div_le_div_of_nonneg_left (pow_nonneg hq m) hp hZ
    _ = c⁻¹ * (q / r)^m := by
      rw [div_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Actual normalized Haar mass outside every open identity neighborhood tends to zero. -/
theorem normalizedOutside_tendsto_zero {n : ℕ} {U : Set (SpecialOrthogonal n)}
    (hU : IsOpen U) (h1 : (1 : SpecialOrthogonal n) ∈ U) :
    Tendsto (fun m : ℕ => ∫ A in Uᶜ, normalizedSeed n m A ∂probabilityHaar n)
      atTop (𝓝 0) := by
  obtain ⟨q, hq0, hq1, hbound⟩ := seed_bound_off_identity_neighborhood hU h1
  obtain ⟨r, hqr, hr1⟩ := exists_between hq1
  have hr : 0 < r := lt_of_le_of_lt hq0 hqr
  have hratio : q / r < 1 := (div_lt_one hr).mpr hqr
  have hlimit : Tendsto (fun m : ℕ =>
      ((probabilityHaar n).real (seedLevel n r))⁻¹ * (q/r)^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq0 hr.le) hratio).const_mul
        (((probabilityHaar n).real (seedLevel n r))⁻¹)
  apply squeeze_zero (fun m => integral_nonneg fun A => normalizedSeed_nonneg n m A)
    (fun m => normalizedOutside_le m hU hq0 hr hr1 hbound) hlimit

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelMass
