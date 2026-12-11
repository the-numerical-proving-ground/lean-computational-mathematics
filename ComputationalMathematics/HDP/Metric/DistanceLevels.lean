import ComputationalMathematics.HDP.Metric.Neighborhood
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic

/-!
# Null positive distance levels and witnessed neighborhoods

Moving-center Lebesgue density makes positive distance levels null for locally
finite uniformly locally doubling measures on proper real normed spaces.
Absolute continuity transfers this to other measures. Positive-radius witnessed
neighborhoods of arbitrary nonempty sets then agree almost everywhere with their
strict-distance representatives, giving completed measurability and their actual
outer values.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace NumStability.HDP.Metric.DistanceLevels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shrinking ball is wholly on the strict side of a positive distance level. -/
lemma inward_center_geometry (x a : E) {d ρ : ℝ} (hd : 0 < d)
    (hxa : dist x a = d) (hρ : 0 < ρ) (hρd : ρ < d / 4) :
    let y := x + (2 * ρ / d) • (a - x)
    dist x y = 2 * ρ ∧ dist y a = d - 2 * ρ := by
  dsimp only
  have hc : 0 ≤ 2 * ρ / d := by positivity
  have hc1 : 0 ≤ 1 - 2 * ρ / d := by
    apply sub_nonneg.mpr
    apply (div_le_one hd).mpr
    linarith
  have hnorm : ‖a - x‖ = d := by simpa [dist_eq_norm, norm_sub_rev] using hxa
  have hnorm' : ‖x - a‖ = d := by simpa [dist_eq_norm] using hxa
  constructor
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hc, hnorm]
    field_simp
  · have hid : x + (2 * ρ / d) • (a - x) - a =
        (1 - 2 * ρ / d) • (x - a) := by module
    rw [dist_eq_norm, hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1, hnorm']
    field_simp

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [SecondCountableTopology E]

/-- Positive distance levels are null for an actual locally doubling measure.
The proof uses moving-center Lebesgue density, not an isoperimetry assumption. -/
theorem positive_infDist_level_null (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] (A : Set E) (hA : IsClosed A)
    (hne : A.Nonempty) (d : ℝ) (hd : 0 < d) :
    μ {x | infDist x A = d} = 0 := by
  let S : Set E := {x | infDist x A = d}
  have hS : MeasurableSet S :=
    (isClosed_eq (continuous_infDist_pt A) continuous_const).measurableSet
  have hfalse : ∀ᵐ x ∂μ.restrict S, False := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S 2,
      ae_restrict_mem hS] with x hx hxS
    obtain ⟨a, ha, hxa⟩ := hA.exists_infDist_eq_dist hne x
    have hxad : dist x a = d := hxa.symm.trans hxS
    let w : ℝ → E := fun ρ => x + (2 * ρ / d) • (a - x)
    have hevent : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < d / 4 :=
      Ioo_mem_nhdsGT (by positivity)
    have hnear : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x ∈ closedBall (w ρ) (2 * ρ) := by
      filter_upwards [hevent] with ρ hρ
      exact (inward_center_geometry x a hd hxad hρ.1 hρ.2).1.le
    have hlim := hx w (fun ρ : ℝ => ρ) tendsto_id hnear
    have hzero : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        μ (S ∩ closedBall (w ρ) ρ) / μ (closedBall (w ρ) ρ) = 0 := by
      filter_upwards [hevent] with ρ hρ
      have hempty : S ∩ closedBall (w ρ) ρ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro z ⟨hzS, hzB⟩
        have hza : infDist z A ≤ dist z a := infDist_le_dist_of_mem ha
        have htri := dist_triangle z (w ρ) a
        have hwa := (inward_center_geometry x a hd hxad hρ.1 hρ.2).2
        have hzw : dist z (w ρ) ≤ ρ := hzB
        change infDist z A = d at hzS
        linarith
      rw [hempty, measure_empty, ENNReal.zero_div]
    have hlimzero : Tendsto
        (fun ρ : ℝ => μ (S ∩ closedBall (w ρ) ρ) / μ (closedBall (w ρ) ρ))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hzero] with ρ hρ
        exact hρ.symm)
    have hbad : (0 : ℝ≥0∞) = 1 := tendsto_nhds_unique hlimzero hlim
    exact zero_ne_one hbad
  have hz := ae_iff.mp hfalse
  simpa [S] using hz

/-- Haar specialization; zero-dimensional spaces need no Nontrivial assumption. -/
theorem haar_positive_infDist_level_null [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (A : Set E) (hA : IsClosed A)
    (hne : A.Nonempty) (d : ℝ) (hd : 0 < d) :
    μ {x | infDist x A = d} = 0 :=
  positive_infDist_level_null μ A hA hne d hd

/-- A measure absolutely continuous with respect to the actual doubling measure
inherits positive distance-level nullity. -/
theorem absolutelyContinuous_positive_infDist_level_null
    (μ ν : Measure E) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hν : ν ≪ μ) (A : Set E) (hA : IsClosed A) (hne : A.Nonempty)
    (d : ℝ) (hd : 0 < d) :
    ν {x | infDist x A = d} = 0 :=
  hν (positive_infDist_level_null μ A hA hne d hd)

/-- The arbitrary witnessed closed neighborhood agrees almost everywhere with
its strict-distance representative. This does not assert Borel measurability of the witnessed neighborhood. -/
theorem witnessed_neighborhood_ae_eq_open
    (μ ν : Measure E) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hν : ν ≪ μ) (A : Set E) (hne : A.Nonempty) (r : ℝ) (hr : 0 < r) :
    NumStability.HDP.Metric.closedRadiusNeighborhood A r =ᵐ[ν]
      {x | infDist x A < r} := by
  have hz : ν {x | infDist x A = r} = 0 := by
    simpa only [infDist_closure] using
      absolutelyContinuous_positive_infDist_level_null μ ν hν (closure A)
        isClosed_closure hne.closure r hr
  have hae : ∀ᵐ x ∂ν, infDist x A ≠ r := by
    simpa only [ae_iff, not_not] using hz
  filter_upwards [hae] with x hx
  change (∃ y ∈ A, dist x y ≤ r) ↔ infDist x A < r
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hle := (infDist_le_dist_of_mem hy).trans hxy
    exact lt_of_le_of_ne hle hx
  · intro h
    obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hne).mp h
    exact ⟨y, hy, hxy.le⟩

/-- Completed measurability and the actual outer value for an arbitrary nonempty set. -/
theorem witnessed_neighborhood_nullMeasurable_and_measure
    (μ ν : Measure E) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hν : ν ≪ μ) (A : Set E) (hne : A.Nonempty) (r : ℝ) (hr : 0 < r) :
    NullMeasurableSet (NumStability.HDP.Metric.closedRadiusNeighborhood A r) ν ∧
      ν (NumStability.HDP.Metric.closedRadiusNeighborhood A r) =
        ν {x | infDist x A < r} := by
  have heq := witnessed_neighborhood_ae_eq_open μ ν hν A hne r hr
  have hopen : MeasurableSet {x | infDist x A < r} :=
    (isOpen_lt (continuous_infDist_pt A) continuous_const).measurableSet
  exact ⟨hopen.nullMeasurableSet.congr heq.symm, measure_congr heq⟩

end NumStability.HDP.Metric.DistanceLevels
