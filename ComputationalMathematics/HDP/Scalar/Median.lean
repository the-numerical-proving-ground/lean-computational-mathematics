import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Medians of real probability laws

Every real probability law admits a median, including laws with atoms.
Measurable pushforward gives a median for any measurable real random variable.
Neither assertion requires integrability, continuity or an atomless law.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NumStability.HDP.Scalar

/-- Every probability measure on the real line has a point with at least
half its mass on each of the two closed half-lines. -/
theorem exists_real_probability_median (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ M : ℝ, (1 / 2 : ℝ) ≤ μ.real (Iic M) ∧
      (1 / 2 : ℝ) ≤ μ.real (Ici M) := by
  classical
  let A : Set ℝ := {x | (1 / 2 : ℝ) ≤ cdf μ x}
  have hA_nonempty : A.Nonempty := by
    have htop : ∀ᶠ x in atTop, (1 / 2 : ℝ) < cdf μ x :=
      (tendsto_order.1 (tendsto_cdf_atTop μ)).1 _ (by norm_num)
    rcases htop.exists with ⟨x, hx⟩
    exact ⟨x, hx.le⟩
  have hA_bddBelow : BddBelow A := by
    have hbot : ∀ᶠ x in atBot, cdf μ x < (1 / 2 : ℝ) :=
      (tendsto_order.1 (tendsto_cdf_atBot μ)).2 _ (by norm_num)
    rcases hbot.exists with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro x hx
    change (1 / 2 : ℝ) ≤ cdf μ x at hx
    by_contra hbx
    have hxb : x ≤ b := (lt_of_not_ge hbx).le
    exact (not_le_of_gt hb) (hx.trans (monotone_cdf μ hxb))
  let M : ℝ := sInf A
  have hbelow : ∀ x : ℝ, x < M → cdf μ x < (1 / 2 : ℝ) := by
    intro x hx
    by_contra hxF
    have hxA : x ∈ A := le_of_not_gt hxF
    exact (not_le_of_gt hx) (csInf_le hA_bddBelow hxA)
  have hM_lower : (1 / 2 : ℝ) ≤ cdf μ M := by
    rw [← (cdf μ).iInf_Ioi_eq M]
    apply le_ciInf
    intro x
    rcases exists_lt_of_csInf_lt hA_nonempty x.2 with ⟨y, hy, hyx⟩
    change (1 / 2 : ℝ) ≤ cdf μ y at hy
    exact hy.trans (monotone_cdf μ hyx.le)
  have hM_left : Function.leftLim (cdf μ) M ≤ (1 / 2 : ℝ) := by
    apply le_of_tendsto ((monotone_cdf μ).tendsto_leftLim M)
    filter_upwards [show ∀ᶠ x in 𝓝[<] M, x ∈ Iio M from self_mem_nhdsWithin] with x hx
    exact (hbelow x hx).le
  have hIci : μ (Ici M) = ENNReal.ofReal (1 - Function.leftLim (cdf μ) M) := by
    calc
      μ (Ici M) = (cdf μ).measure (Ici M) :=
        congrArg (fun ν : Measure ℝ => ν (Ici M)) (measure_cdf μ).symm
      _ = ENNReal.ofReal (1 - Function.leftLim (cdf μ) M) :=
        (cdf μ).measure_Ici (tendsto_cdf_atTop μ) M
  refine ⟨M, ?_, ?_⟩
  · simpa only [cdf_eq_real] using hM_lower
  · change (1 / 2 : ℝ) ≤ (μ (Ici M)).toReal
    rw [hIci, ENNReal.toReal_ofReal (by linarith :
      0 ≤ 1 - Function.leftLim (cdf μ) M)]
    linarith

/-- Every measurable real random variable on any probability space admits
a median. No integrability assumption or preselected median is needed. -/
theorem exists_median_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    ∃ M : ℝ, (1 / 2 : ℝ) ≤ μ.real {ω | f ω ≤ M} ∧
      (1 / 2 : ℝ) ≤ μ.real {ω | M ≤ f ω} := by
  let ν : Measure ℝ := μ.map f
  let : IsProbabilityMeasure ν := inferInstance
  rcases exists_real_probability_median ν with ⟨M, hleft, hright⟩
  refine ⟨M, ?_, ?_⟩
  · change (1 / 2 : ℝ) ≤ (μ.map f).real (Iic M) at hleft
    rw [map_measureReal_apply hf measurableSet_Iic] at hleft
    exact hleft
  · change (1 / 2 : ℝ) ≤ (μ.map f).real (Ici M) at hright
    rw [map_measureReal_apply hf measurableSet_Ici] at hright
    exact hright

end NumStability.HDP.Scalar
