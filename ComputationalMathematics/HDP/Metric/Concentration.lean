import ComputationalMathematics.HDP.Scalar.SubGaussianCentering

import ComputationalMathematics.HDP.Metric.Neighborhood
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

/-!
# Concentration from geometric expansion

Half-set expansion implies median tails and mean-centered sub-Gaussian bounds.
The domain itself carries the metric. The estimates include zero Lipschitz scale
and the literal infimum over admissible real Lipschitz constants.
-/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace NumStability.HDP.Metric.Concentration
open NumStability.HDP.Metric
variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]

/-- A generic geometric half-set inequality, using outer area and real radii. -/
def HalfSetBlowup (μ : Measure α) (c : ℝ) : Prop :=
  ∀ A : Set α, 1/2 ≤ μ.real A → ∀ r : ℝ, 0 ≤ r →
    1 - 2 * Real.exp (-(c * r^2)) ≤ μ.real (closedRadiusNeighborhood A r)

/-- A median is recorded by its two closed half-mass inequalities. -/
def IsMedian (μ : Measure α) (f : α → ℝ) (M : ℝ) : Prop :=
  1/2 ≤ μ.real {x | f x ≤ M} ∧ 1/2 ≤ μ.real {x | M ≤ f x}

/-- The half-set estimate and literal witness inclusion give one upper tail. -/
theorem upper_tail_from_half_set {μ : Measure α} [IsProbabilityMeasure μ]
    {c : ℝ} (hB : HalfSetBlowup μ c) {f : α → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (M : ℝ) (hM : 1/2 ≤ μ.real {x | f x ≤ M})
    (r : ℝ) (hr : 0 ≤ r) :
    μ.real {x | M + (L : ℝ)*r < f x} ≤ 2 * Real.exp (-(c*r^2)) := by
  have hb := hB {x | f x ≤ M} hM r hr
  have hi := measureReal_mono (μ := μ) (closedRadiusNeighborhood_sublevel_subset hf M r)
  have hm : MeasurableSet {x | f x ≤ M + (L : ℝ)*r} :=
    measurableSet_le hf.continuous.measurable measurable_const
  have hsum := probReal_add_probReal_compl (μ := μ) hm
  have hsum' : μ.real {x | f x ≤ M + (L : ℝ)*r} +
      μ.real {x | M + (L : ℝ)*r < f x} = 1 := by
    simpa only [Set.compl_ofPred, not_le] using hsum
  linarith

/-- Applying the upper-tail estimate to the negative function gives the lower tail. -/
theorem lower_tail_from_half_set {μ : Measure α} [IsProbabilityMeasure μ]
    {c : ℝ} (hB : HalfSetBlowup μ c) {f : α → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (M : ℝ) (hM : 1/2 ≤ μ.real {x | M ≤ f x})
    (r : ℝ) (hr : 0 ≤ r) :
    μ.real {x | f x < M - (L : ℝ)*r} ≤ 2 * Real.exp (-(c*r^2)) := by
  have heq : {x : α | -f x ≤ -M} = {x | M ≤ f x} := by
    ext x
    simp only [Set.mem_ofPred_eq, neg_le_neg_iff]
  have hm : 1/2 ≤ μ.real {x : α | -f x ≤ -M} := by rw [heq]; exact hM
  have hb := upper_tail_from_half_set hB hf.neg (-M) hm r hr
  have hev : {x : α | -M + (L : ℝ)*r < -f x} = {x | f x < M - (L : ℝ)*r} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  change μ.real {x : α | -M+(L : ℝ)*r < -f x} ≤ 2 * Real.exp (-(c*r^2)) at hb
  rw [hev] at hb
  exact hb

/-- Both median halves yield a genuine two-sided concentration bound. -/
theorem median_strict_tail_from_half_set {μ : Measure α} [IsProbabilityMeasure μ]
    {c : ℝ} (hB : HalfSetBlowup μ c) {f : α → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (M : ℝ) (hM : IsMedian μ f M)
    (r : ℝ) (hr : 0 ≤ r) :
    μ.real {x | (L : ℝ)*r < |f x - M|} ≤ 4 * Real.exp (-(c*r^2)) := by
  have hu := upper_tail_from_half_set hB hf M hM.1 r hr
  have hl := lower_tail_from_half_set hB hf M hM.2 r hr
  have heq : {x : α | (L : ℝ)*r < |f x-M|} =
      {x | M+(L : ℝ)*r < f x} ∪ {x | f x < M-(L : ℝ)*r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · left; linarith
      · right; linarith
  rw [heq]
  have hi := measureReal_union_le (μ := μ)
    {x : α | M+(L : ℝ)*r < f x} {x | f x < M-(L : ℝ)*r}
  linarith
end NumStability.HDP.Metric.Concentration


namespace NumStability.HDP.Metric.Concentration
open MeasureTheory
open NumStability.HDP.Scalar.SubGaussian
open scoped NNReal ENNReal

/-- A fixed scale factor, depending only on the geometric constant. -/
noncomputable def meanPsiTwoFactor (c : ℝ) : ℝ :=
  (1 + 32 * Real.exp 1) * (4096 * Real.exp 1) *
    subGaussianTailThresholdScale 4 2 * (2 / Real.sqrt c)

lemma meanPsiTwoFactor_pos {c : ℝ} (hc : 0 < c) : 0 < meanPsiTwoFactor c := by
  have hq : 0 < subGaussianTailThresholdScale 4 2 := by
    unfold subGaussianTailThresholdScale
    rw [ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ 2)]
    exact inv_pos.mpr (Real.sqrt_pos.mpr
      (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))))
  unfold meanPsiTwoFactor
  exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) hq)
    (div_pos (by norm_num) (Real.sqrt_pos.mpr hc))

/-- Strict median concentration gives a closed-tail bound at positive Lipschitz scale.
The half-threshold avoids making an invalid strict-to-closed event conversion. -/
theorem median_closed_tail_from_half_set
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) (hB : HalfSetBlowup μ c)
    {f : α → ℝ} {L : ℝ≥0} (hL : 0 < L)
    (hf : LipschitzWith L f) (M : ℝ) (hM : IsMedian μ f M) :
    ∀ t : ℝ, 0 ≤ t →
      μ.real {x | |f x - M| ≥ t} ≤
        4 * Real.exp (-t^2 / (2 * (L : ℝ) / Real.sqrt c)^2) := by
  intro t ht
  have hprob (s : Set α) : μ.real s ≤ 1 := by
    calc
      μ.real s ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ s)
      _ = 1 := probReal_univ
  by_cases ht0 : t = 0
  · subst t
    calc
      μ.real {x | |f x - M| ≥ 0} ≤ 1 := hprob _
      _ ≤ 4 * Real.exp (-(0 : ℝ)^2 / (2 * (L : ℝ) / Real.sqrt c)^2) := by
        have hz : 0 ≤ -(0 : ℝ)^2 / (2 * (L : ℝ) / Real.sqrt c)^2 :=
          div_nonneg (by norm_num) (sq_nonneg _)
        have he := Real.one_le_exp hz
        nlinarith
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hLreal : 0 < (L : ℝ) := hL
  let r : ℝ := t / (2 * (L : ℝ))
  let K : ℝ := 2 * (L : ℝ) / Real.sqrt c
  have hr : 0 ≤ r := (div_pos htpos (mul_pos (by norm_num) hLreal)).le
  have hwidth : (L : ℝ) * r = t / 2 := by
    dsimp [r]
    field_simp [ne_of_gt hLreal]
  have hevent : {x : α | |f x - M| ≥ t} ⊆
      {x : α | (L : ℝ) * r < |f x - M|} := by
    intro x hx
    change t ≤ |f x - M| at hx
    change (L : ℝ) * r < |f x - M|
    rw [hwidth]
    linarith
  have hKsq : K^2 = 4 * (L : ℝ)^2 / c := by
    dsimp [K]
    rw [div_pow, Real.sq_sqrt hc.le]
    ring
  have hexponent : -(c * r^2) = -t^2 / K^2 := by
    rw [hKsq]
    dsimp [r]
    (field_simp [ne_of_gt hc, ne_of_gt hLreal]; ring)
  calc
    μ.real {x | |f x - M| ≥ t} ≤
        μ.real {x | (L : ℝ) * r < |f x - M|} := measureReal_mono hevent
    _ ≤ 4 * Real.exp (-(c * r^2)) :=
      median_strict_tail_from_half_set hB hf M hM r hr
    _ = 4 * Real.exp (-t^2 / (2 * (L : ℝ) / Real.sqrt c)^2) := by
      rw [hexponent]

/-- A positive Lipschitz scale yields the exact existing intrinsic gauge about the mean.
No ambient extension of f is used: α itself is its entire domain. -/
theorem mean_psiTwo_from_half_set_pos
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) (hB : HalfSetBlowup μ c)
    {f : α → ℝ} {L : ℝ≥0} (hL : 0 < L)
    (hf : LipschitzWith L f) (M : ℝ) (hM : IsMedian μ f M) :
    Integrable f μ ∧
      PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤
        ENNReal.ofReal (meanPsiTwoFactor c * (L : ℝ)) := by
  let X : α → ℝ := fun x => f x - M
  let K : ℝ := 2 * (L : ℝ) / Real.sqrt c
  have hK : 0 < K := div_pos (by positivity) (Real.sqrt_pos.mpr hc)
  have hX : Measurable X := hf.continuous.measurable.sub measurable_const
  have hTail := median_closed_tail_from_half_set hc hB hL hf M hM
  obtain ⟨K', hK', hK'bound, hTail'⟩ :=
    subGaussianTailThreshold_rescale (A := 4) (B := 2)
      (by norm_num) (by norm_num) hK hTail
  have hProp : SubGaussianProperty μ X .tail K' := ⟨hX, hK', hTail'⟩
  have hGauge : PsiTwoGauge μ X ≤ ENNReal.ofReal ((4096 * Real.exp 1) * K') :=
    psiTwoGauge_le_of_property .tail hK' hProp
  have hFinite : PsiTwoGauge μ X < ∞ :=
    lt_of_le_of_lt hGauge ENNReal.ofReal_lt_top
  have hSub : IsSubGaussian μ X :=
    (isSubGaussian_iff_psiTwoNorm_finite (μ := μ) (X := X)).mpr hFinite
  have hMomentOne := (psiTwoGaugeToLpMomentGrowth hX hFinite).2 1 (by norm_num)
  have hAbsInt : Integrable (fun x => |X x|) μ := by simpa using hMomentOne.1
  have hIntX : Integrable X μ := by
    apply (integrable_norm_iff hX.aestronglyMeasurable).mp
    simpa [Real.norm_eq_abs] using hAbsInt
  have hIntf : Integrable f μ := by
    convert hIntX.add (integrable_const M) using 1
    funext x
    dsimp [X]
    ring
  have hMeanX : (∫ x, X x ∂μ) = (∫ x, f x ∂μ) - M := by
    dsimp [X]
    rw [integral_sub hIntf (integrable_const M)]
    simp
  have hCenterEq : (fun x => X x - ∫ y, X y ∂μ) =
      (fun x => f x - ∫ y, f y ∂μ) := by
    funext x
    rw [hMeanX]
    dsimp [X]
    ring
  have hCenter := (centeredSubGaussianPsiTwoNorm hSub).2
  rw [hCenterEq] at hCenter
  have hScale :
      (1 + 32 * Real.exp 1) * ((4096 * Real.exp 1) * K') ≤
        meanPsiTwoFactor c * (L : ℝ) := by
    calc
      (1 + 32 * Real.exp 1) * ((4096 * Real.exp 1) * K') ≤
          (1 + 32 * Real.exp 1) * ((4096 * Real.exp 1) *
            (subGaussianTailThresholdScale 4 2 * K)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hK'bound (by positivity)) (by positivity)
      _ = meanPsiTwoFactor c * (L : ℝ) := by
        dsimp [meanPsiTwoFactor, K]
        ring
  refine ⟨hIntf, ?_⟩
  calc
    PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤
        ENNReal.ofReal (1 + 32 * Real.exp 1) * PsiTwoGauge μ X := hCenter
    _ ≤ ENNReal.ofReal (1 + 32 * Real.exp 1) *
        ENNReal.ofReal ((4096 * Real.exp 1) * K') := mul_le_mul_right hGauge _
    _ = ENNReal.ofReal
        ((1 + 32 * Real.exp 1) * ((4096 * Real.exp 1) * K')) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + 32 * Real.exp 1)]
    _ ≤ ENNReal.ofReal (meanPsiTwoFactor c * (L : ℝ)) := ENNReal.ofReal_mono hScale

/-- Zero Lipschitz scale is dealt with without division by L. -/
theorem mean_psiTwo_from_half_set
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) (hB : HalfSetBlowup μ c)
    {f : α → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (M : ℝ) (hM : IsMedian μ f M) :
    Integrable f μ ∧
      PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤
        ENNReal.ofReal (meanPsiTwoFactor c * (L : ℝ)) := by
  by_cases hL : L = 0
  · subst L
    let : Nonempty α := nonempty_of_isProbabilityMeasure μ
    let a : α := Classical.choice (inferInstance : Nonempty α)
    have hfconst : f = fun _ : α => f a :=
      funext (fun x => (LipschitzWith.zero_iff f).mp hf x a)
    have hIntf : Integrable f μ := by rw [hfconst]; exact integrable_const _
    have hCenterEq : (fun x => f x - ∫ y, f y ∂μ) = (fun _ : α => (0 : ℝ)) := by
      rw [hfconst]
      funext x
      simp
    refine ⟨hIntf, ?_⟩
    rw [hCenterEq]
    simp [PsiTwoNorm, psiTwoGauge_zero]
  · exact mean_psiTwo_from_half_set_pos hc hB (bot_lt_iff_ne_bot.mpr hL) hf M hM

/-- The universal constant occurs before every space, measure, function, scale and median. -/
theorem mean_psiTwo_from_half_set_uniform (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
        {μ : Measure α} [IsProbabilityMeasure μ]
        (_hB : HalfSetBlowup μ c) {f : α → ℝ} {L : ℝ≥0},
        LipschitzWith L f → ∀ M : ℝ, IsMedian μ f M →
          Integrable f μ ∧
            PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤
              ENNReal.ofReal (C * (L : ℝ)) := by
  refine ⟨meanPsiTwoFactor c, meanPsiTwoFactor_pos hc, ?_⟩
  intro α _ _ _ μ _ hB f L hf M hM
  exact mean_psiTwo_from_half_set hc hB hf M hM

end NumStability.HDP.Metric.Concentration

namespace NumStability.HDP.Metric.Concentration
open MeasureTheory
open NumStability.HDP.Scalar.SubGaussian
open scoped NNReal ENNReal

/-- Bounds at every nonnegative real scale pass to the literal real infimum. -/
theorem ennreal_bound_at_real_sInf {s : Set ℝ} (hs : s.Nonempty)
    (hs0 : ∀ L ∈ s, 0 ≤ L) {C : ℝ} (hC : 0 < C) {b : ℝ≥0∞}
    (hb : ∀ L ∈ s, b ≤ ENNReal.ofReal (C * L)) :
    b ≤ ENNReal.ofReal (C * sInf s) := by
  obtain ⟨L0, hL0⟩ := hs
  have hfinite : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb L0 hL0)
  have hreal (L : ℝ) (hL : L ∈ s) : b.toReal ≤ C * L := by
    have hi := (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mpr (hb L hL)
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (hs0 L hL))] using hi
  have hlower : b.toReal / C ≤ sInf s := by
    apply le_csInf ⟨L0, hL0⟩
    intro L hL
    exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hreal L hL)
  have hfinal : b.toReal ≤ C * sInf s := by
    simpa only [mul_comm] using (div_le_iff₀ hC).mp hlower
  calc
    b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ ENNReal.ofReal (C * sInf s) := ENNReal.ofReal_mono hfinal

/-- The literal admissible-real-constant set; no NNReal clipping is built into it. -/
def realLipschitzConstants {α : Type*} [PseudoMetricSpace α] (f : α → ℝ) : Set ℝ :=
  {L | ∀ x y, dist (f x) (f y) ≤ L * dist x y}

/-- Two distinct domain points exclude negative admissible constants. -/
theorem realLipschitzConstant_nonneg
    {α : Type*} [MetricSpace α] [Nontrivial α] {f : α → ℝ} {L : ℝ}
    (hL : L ∈ realLipschitzConstants f) : 0 ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hbound : dist (f x) (f y) ≤ L * dist x y := hL x y
  have hnonneg : 0 ≤ dist (f x) (f y) := dist_nonneg
  by_contra hneg
  have hproduct : L * dist x y < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hd
  linarith

/-- Intrinsic mean concentration at the source's literal real sInf seminorm.
Nontriviality excludes negative L; nonempty admissibility is actual Lipschitzness. -/
theorem mean_psiTwo_from_half_set_sInf
    {α : Type*} [MetricSpace α] [Nontrivial α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) (hB : HalfSetBlowup μ c)
    {f : α → ℝ} (hf : (realLipschitzConstants f).Nonempty)
    (M : ℝ) (hM : IsMedian μ f M) :
    Integrable f μ ∧
      PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤
        ENNReal.ofReal (meanPsiTwoFactor c * sInf (realLipschitzConstants f)) := by
  have hscales (L : ℝ) (hL : L ∈ realLipschitzConstants f) :
      Integrable f μ ∧
        PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤
          ENNReal.ofReal (meanPsiTwoFactor c * L) := by
    let K : ℝ≥0 := ⟨L, realLipschitzConstant_nonneg hL⟩
    have hLip : LipschitzWith K f := LipschitzWith.of_dist_le_mul hL
    exact mean_psiTwo_from_half_set hc hB hLip M hM
  obtain ⟨L0, hL0⟩ := hf
  refine ⟨(hscales L0 hL0).1, ?_⟩
  exact ennreal_bound_at_real_sInf ⟨L0, hL0⟩ (fun L hL => realLipschitzConstant_nonneg hL)
    (meanPsiTwoFactor_pos hc) (fun L hL => (hscales L hL).2)

/-- The literal-infimum form has the same universal quantifier order. -/
theorem mean_psiTwo_from_half_set_sInf_uniform (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [MetricSpace α] [Nontrivial α] [MeasurableSpace α] [BorelSpace α]
        {μ : Measure α} [IsProbabilityMeasure μ]
        (_hB : HalfSetBlowup μ c) {f : α → ℝ},
        (realLipschitzConstants f).Nonempty → ∀ M : ℝ, IsMedian μ f M →
          Integrable f μ ∧
            PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤
              ENNReal.ofReal (C * sInf (realLipschitzConstants f)) := by
  refine ⟨meanPsiTwoFactor c, meanPsiTwoFactor_pos hc, ?_⟩
  intro α _ _ _ _ μ _ hB f hf M hM
  exact mean_psiTwo_from_half_set_sInf hc hB hf M hM

end NumStability.HDP.Metric.Concentration
