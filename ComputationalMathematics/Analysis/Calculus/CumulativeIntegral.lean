import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cumulative integrals of continuous densities

The integral over a closed lower half-line has the original continuous integrand
as its derivative. For an integrable strictly positive density, it is strictly
increasing and its range is the open interval between zero and its total mass.
The endpoint limits require only integrability.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NumStability

/-- The integral of a real function over the closed lower half-line. -/
def cumulativeIntegral (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, f t

/-- Express a cumulative integral using an interval integral based at zero. -/
lemma cumulativeIntegral_eq (f : ℝ → ℝ) (hf : Integrable f) (x : ℝ) :
    cumulativeIntegral f x = cumulativeIntegral f 0 + ∫ t in (0 : ℝ)..x, f t := by
  have h := intervalIntegral.integral_Iic_sub_Iic
    (hf.integrableOn (s := Iic (0 : ℝ))) (hf.integrableOn (s := Iic x))
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The cumulative integral of a continuous integrable function has derivative `f x`. -/
lemma hasDerivAt_cumulativeIntegral (f : ℝ → ℝ) (hc : Continuous f)
    (hf : Integrable f) (x : ℝ) : HasDerivAt (cumulativeIntegral f) (f x) x := by
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (cumulativeIntegral f 0)
  convert h using 1
  funext y
  exact cumulativeIntegral_eq f hf y

/-- Strict positivity of a continuous integrable density makes its cumulative integral strictly increasing. -/
lemma strictMono_cumulativeIntegral (f : ℝ → ℝ) (hc : Continuous f)
    (hf : Integrable f) (hp : ∀ x, 0 < f x) : StrictMono (cumulativeIntegral f) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_cumulativeIntegral f hc hf x).deriv]
  exact hp x

/-- At positive infinity the cumulative integral tends to the total integral. -/
lemma tendsto_cumulativeIntegral_atTop (f : ℝ → ℝ) (hf : Integrable f) :
    Tendsto (cumulativeIntegral f) atTop (𝓝 (∫ t, f t)) := by
  have h := tendsto_setIntegral_of_monotone (μ := (volume : Measure ℝ))
    (s := fun x : ℝ => Iic x) (fun _ => measurableSet_Iic)
    (fun _ _ h => Iic_subset_Iic.mpr h) hf.integrableOn
  simpa only [iUnion_Iic, setIntegral_univ, cumulativeIntegral] using! h

/-- At negative infinity the cumulative integral tends to zero. -/
lemma tendsto_cumulativeIntegral_atBot (f : ℝ → ℝ) (hf : Integrable f) :
    Tendsto (cumulativeIntegral f) atBot (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := (volume : Measure ℝ))
    (s := fun x : ℝ => Iic (-x)) (fun _ => measurableSet_Iic)
    (fun _ _ h => Iic_subset_Iic.mpr (neg_le_neg h)) ⟨0, hf.integrableOn⟩
  have hset : (⋂ x : ℝ, Iic (-x)) = ∅ := by
    ext t
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false]
    intro ht
    have := ht (1 - t)
    linarith
  have hzero : Tendsto (fun x : ℝ => cumulativeIntegral f (-x)) atTop (𝓝 0) := by
    simpa only [hset, setIntegral_empty, cumulativeIntegral] using h
  have hn := hzero.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, neg_neg] using hn

/-- A continuous integrable strictly positive density parametrizes exactly the open interval of masses. -/
lemma range_cumulativeIntegral (f : ℝ → ℝ) (hc : Continuous f)
    (hf : Integrable f) (hp : ∀ x, 0 < f x) :
    Set.range (cumulativeIntegral f) = Ioo 0 (∫ t, f t) := by
  have hs := strictMono_cumulativeIntegral f hc hf hp
  have hcont : Continuous (cumulativeIntegral f) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (hasDerivAt_cumulativeIntegral f hc hf x).continuousAt)
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    constructor
    · have hn : 0 ≤ cumulativeIntegral f (x - 1) := integral_nonneg (fun y => (hp y).le)
      exact hn.trans_lt (hs (by linarith : x - 1 < x))
    · have hu : cumulativeIntegral f (x + 1) ≤ ∫ t, f t :=
        setIntegral_le_integral hf (Filter.Eventually.of_forall (fun y => (hp y).le))
      exact (hs (by linarith : x < x + 1)).trans_le hu
  · intro ht
    have hl : ∀ᶠ x in atBot, cumulativeIntegral f x < t :=
      (tendsto_order.1 (tendsto_cumulativeIntegral_atBot f hf)).2 _ ht.1
    have hr : ∀ᶠ x in atTop, t < cumulativeIntegral f x :=
      (tendsto_order.1 (tendsto_cumulativeIntegral_atTop f hf)).1 _ ht.2
    obtain ⟨a, ha⟩ := hl.exists
    obtain ⟨b, hb⟩ := hr.exists
    exact intermediate_value_univ a b hcont ⟨ha.le, hb.le⟩

end NumStability
