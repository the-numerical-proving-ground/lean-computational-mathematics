import ComputationalMathematics.HDP.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gaussian CDF transport to the uniform interval and cube

Continuous strictly increasing probability CDFs push their law to the uniform
unit interval. This gives the actual scalar Gaussian transform, arbitrary finite
Gaussian products, and measurable realizations with the corresponding joint law.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace NumStability.HDP.Probability.GaussianCDFTransform

/-- Unnormalized restriction has mass one because the interval has length one. -/
def uniformUnitInterval : Measure ℝ :=
  (volume : Measure ℝ).restrict (Icc 0 1)

lemma uniformUnitInterval_Iic (t : ℝ) :
    uniformUnitInterval (Iic t) = ENNReal.ofReal (min t 1) := by
  rw [uniformUnitInterval, Measure.restrict_apply measurableSet_Iic]
  have hset : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min t 1) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [hset, Real.volume_Icc, sub_zero]

/-- Full Lebesgue support forces the CDF to increase on every real interval. -/
theorem strictMono_cdf_of_volume_absolutelyContinuous (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hvol : (volume : Measure ℝ) ≪ μ) :
    StrictMono (cdf μ : ℝ → ℝ) := by
  intro a b hab
  by_contra hnot
  have hle : cdf μ b ≤ cdf μ a := le_of_not_gt hnot
  have hz : (cdf μ).measure (Ioc a b) = 0 := by
    rw [(cdf μ).measure_Ioc]
    exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle)
  have hμ : μ (Ioc a b) = 0 := by simpa only [measure_cdf] using hz
  have hv : (volume : Measure ℝ) (Ioc a b) = 0 := hvol hμ
  rw [Real.volume_Ioc] at hv
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hv

lemma cdf_pos_of_strictMono (μ : Measure ℝ)
    (hs : StrictMono (cdf μ : ℝ → ℝ)) (x : ℝ) : 0 < cdf μ x := by
  have h := hs (show x - 1 < x by linarith)
  exact lt_of_le_of_lt (cdf_nonneg μ (x - 1)) h

lemma cdf_lt_one_of_strictMono (μ : Measure ℝ)
    (hs : StrictMono (cdf μ : ℝ → ℝ)) (x : ℝ) : cdf μ x < 1 := by
  have h := hs (show x < x + 1 by linarith)
  exact lt_of_lt_of_le h (cdf_le_one μ (x + 1))

/-- Continuous strictly increasing probability CDFs attain every interior level. -/
lemma exists_cdf_eq_of_continuous (μ : Measure ℝ)
    (hc : Continuous (cdf μ : ℝ → ℝ)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ x : ℝ, cdf μ x = t := by
  have hleft : ∀ᶠ x in atBot, cdf μ x < t :=
    (tendsto_order.1 (tendsto_cdf_atBot μ)).2 _ ht0
  have hright : ∀ᶠ x in atTop, t < cdf μ x :=
    (tendsto_order.1 (tendsto_cdf_atTop μ)).1 _ ht1
  obtain ⟨a, ha⟩ := hleft.exists
  obtain ⟨b, hb⟩ := hright.exists
  exact intermediate_value_univ a b hc ⟨ha.le, hb.le⟩

/-- Scalar probability-integral transform proved from CDF structure, with no
pushforward law among its hypotheses. -/
theorem map_cdf_uniform_of_continuous_strictMono (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hc : Continuous (cdf μ : ℝ → ℝ))
    (hs : StrictMono (cdf μ : ℝ → ℝ)) :
    μ.map (cdf μ) = uniformUnitInterval := by
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hc.measurable measurableSet_Iic, uniformUnitInterval_Iic]
  by_cases ht0 : t ≤ 0
  · have hpre : (cdf μ) ⁻¹' Iic t = (∅ : Set ℝ) := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact not_le_of_gt (lt_of_le_of_lt ht0 (cdf_pos_of_strictMono μ hs x))
    rw [hpre, measure_empty, min_eq_left (ht0.trans zero_le_one)]
    exact (ENNReal.ofReal_eq_zero.mpr ht0).symm
  · have htpos : 0 < t := lt_of_not_ge ht0
    by_cases ht1 : 1 ≤ t
    · have hpre : (cdf μ) ⁻¹' Iic t = (univ : Set ℝ) := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (cdf_le_one μ x).trans ht1
      rw [hpre, measure_univ, min_eq_right ht1, ENNReal.ofReal_one]
    · obtain ⟨x, hx⟩ := exists_cdf_eq_of_continuous μ hc htpos (lt_of_not_ge ht1)
      have hpre : (cdf μ) ⁻¹' Iic t = Iic x := by
        ext y
        change cdf μ y ≤ t ↔ y ≤ x
        rw [← hx]
        exact hs.le_iff_le
      rw [hpre, ← ofReal_cdf μ x, hx, min_eq_left (le_of_not_ge ht1)]

/-- The actual CDF of every nondegenerate Gaussian transports it to uniform. -/
theorem gaussian_cdf_map_uniform (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal m v).map (cdf (gaussianReal m v)) =
      (volume : Measure ℝ).restrict (Icc 0 1) := by
  let : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  exact map_cdf_uniform_of_continuous_strictMono (gaussianReal m v)
    (NumStability.HDP.Probability.continuous_cdf_of_noAtoms _)
    (strictMono_cdf_of_volume_absolutelyContinuous _
      (gaussianReal_absolutelyContinuous' m hv))

/-- Actual finite Gaussian product law: no independence or PIT oracle is assumed. -/
theorem gaussian_cdf_pi_map_uniform {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    (Measure.pi (fun i => gaussianReal (m i) (v i))).map
        (fun x i => cdf (gaussianReal (m i) (v i)) (x i)) =
      Measure.pi (fun _ : ι => (volume : Measure ℝ).restrict (Icc 0 1)) := by
  have hc (i : ι) : Continuous (cdf (gaussianReal (m i) (v i)) : ℝ → ℝ) := by
    let : NullSingletonClass (gaussianReal (m i) (v i)) := nullSingletonClass_gaussianReal (hv i)
    exact NumStability.HDP.Probability.continuous_cdf_of_noAtoms _
  calc
    _ = Measure.pi (fun i =>
        (gaussianReal (m i) (v i)).map (cdf (gaussianReal (m i) (v i)))) :=
      Measure.pi_map_pi (fun i => (hc i).measurable.aemeasurable)
    _ = _ := by
      congr 1
      funext i
      exact gaussian_cdf_map_uniform (m i) (v i) (hv i)

/-- In particular every finite product of actual standard Gaussian variables,
including the empty product, maps to actual uniform product measure. -/
theorem standardGaussian_cdf_pi_map_uniform (n : ℕ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
        (fun x i => cdf (gaussianReal 0 1) (x i)) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1)) := by
  exact gaussian_cdf_pi_map_uniform (fun _ => 0) (fun _ => 1) (by intro i; norm_num)

/-- Arbitrary measurable realizations with the actual joint standard Gaussian
law transport by composition; there is no finite-support or iid-law surrogate. -/
theorem standardGaussian_cdf_realization_map_uniform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (Z : Ω → Fin n → ℝ) (hZ : Measurable Z)
    (hLaw : μ.map Z = Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :
    μ.map (fun ω i => cdf (gaussianReal 0 1) (Z ω i)) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1)) := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hc : Continuous (cdf (gaussianReal 0 1) : ℝ → ℝ) :=
    NumStability.HDP.Probability.continuous_cdf_of_noAtoms _
  have hT : Measurable (fun x : Fin n → ℝ => fun i => cdf (gaussianReal 0 1) (x i)) :=
    Measurable.of_eval (fun i => hc.measurable.comp (measurable_pi_apply i))
  calc
    _ = (μ.map Z).map (fun x i => cdf (gaussianReal 0 1) (x i)) := by
      rw [Measure.map_map hT hZ]
      rfl
    _ = _ := by rw [hLaw, standardGaussian_cdf_pi_map_uniform]

end NumStability.HDP.Probability.GaussianCDFTransform
