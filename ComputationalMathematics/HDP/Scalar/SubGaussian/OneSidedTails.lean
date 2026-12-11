import ComputationalMathematics.HDP.Scalar.SubGaussianCentering
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# One-sided tails and centered sub-Gaussian bounds

Two explicit Gaussian tails imply integrability and a universal centered intrinsic psi-two norm bound, using the existing scalar centering API.
-/

noncomputable section

namespace NumStability.HDP.Scalar.SubGaussian.OneSidedTails

open MeasureTheory
open scoped ENNReal
open NumStability.HDP.Scalar.SubGaussian

/-- The point called `m` need not additionally be certified a median:
    the two explicit tails already imply the required scalar conclusion. -/
theorem one_sided_tails_centered_psiTwo_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : Ω → ℝ) (m L : ℝ),
        Measurable Z → 0 < L →
        (∀ t : ℝ, 0 < t → μ.real {ω | m + t ≤ Z ω} ≤
          2 * Real.exp (-(t ^ 2 / (16 * L ^ 2)))) →
        (∀ t : ℝ, 0 < t → μ.real {ω | Z ω ≤ m - t} ≤
          2 * Real.exp (-(t ^ 2 / (16 * L ^ 2)))) →
        Integrable Z μ ∧
          PsiTwoNorm μ (fun ω => Z ω - ∫ η, Z η ∂μ) ≤
            ENNReal.ofReal (C * L) := by
  let S : ℝ := subGaussianTailThresholdScale 4 2
  let C : ℝ := (1 + 32 * Real.exp 1) * (4096 * Real.exp 1) * (S * 4)
  have hSone : 1 ≤ S :=
    one_le_subGaussianTailThresholdScale (by norm_num) (by norm_num)
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hSone
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro Ω _ μ _ Z m L hZ hL hUpper hLower
  let X : Ω → ℝ := fun ω => Z ω - m
  have hX : Measurable X := hZ.sub measurable_const
  have hTailFour : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | |X ω| ≥ t} ≤ 4 * Real.exp (-t ^ 2 / (4 * L) ^ 2) := by
    intro t ht
    by_cases htzero : t = 0
    · subst t
      simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero, zero_div,
        Real.exp_zero, mul_one]
      exact measureReal_le_one.trans (by norm_num)
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm htzero)
      let U : Set Ω := {ω | m + t ≤ Z ω}
      let V : Set Ω := {ω | Z ω ≤ m - t}
      have hsubset : {ω | |X ω| ≥ t} ⊆ U ∪ V := by
        intro ω hω
        change t ≤ |Z ω - m| at hω
        rcases le_total 0 (Z ω - m) with hnonneg | hnonpos
        · left
          change m + t ≤ Z ω
          rw [abs_of_nonneg hnonneg] at hω
          linarith
        · right
          change Z ω ≤ m - t
          rw [abs_of_nonpos hnonpos] at hω
          linarith
      have harg : -(t ^ 2 / (16 * L ^ 2)) = -t ^ 2 / (4 * L) ^ 2 := by
        rw [show (4 * L) ^ 2 = 16 * L ^ 2 by ring]
        ring
      calc
        μ.real {ω | |X ω| ≥ t} ≤ μ.real (U ∪ V) := measureReal_mono hsubset
        _ ≤ μ.real U + μ.real V := measureReal_union_le U V
        _ ≤ 2 * Real.exp (-(t ^ 2 / (16 * L ^ 2))) +
              2 * Real.exp (-(t ^ 2 / (16 * L ^ 2))) :=
          add_le_add (hUpper t htpos) (hLower t htpos)
        _ = 4 * Real.exp (-t ^ 2 / (4 * L) ^ 2) := by rw [harg]; ring
  obtain ⟨K, hK, hKbound, hTailTwo⟩ :=
    subGaussianTailThreshold_rescale (A := 4) (B := 2)
      (by norm_num) (by norm_num) (show 0 < 4 * L by positivity) hTailFour
  have hGrowth := tailToLpMomentGrowth hX hK hTailTwo
  have hAbsInt : Integrable (fun ω => |X ω|) μ := by
    simpa using (hGrowth.2 1 (by norm_num : (1 : ℝ) ≤ 1)).1
  have hXInt : Integrable X μ := by
    apply (integrable_norm_iff hX.aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs] using hAbsInt
  have hZInt : Integrable Z μ := by
    convert hXInt.add (integrable_const m) using 1
    funext ω
    dsimp [X]
    ring
  have hGauge : PsiTwoGauge μ X ≤ ENNReal.ofReal ((4096 * Real.exp 1) * K) :=
    psiTwoGauge_le_of_property .tail hK
      (show SubGaussianProperty μ X .tail K from ⟨hX, hK, hTailTwo⟩)
  have hFinite : PsiTwoNorm μ X < ∞ := by
    change PsiTwoGauge μ X < ∞
    exact lt_of_le_of_lt hGauge ENNReal.ofReal_lt_top
  have hSub : IsSubGaussian μ X := isSubGaussian_iff_psiTwoNorm_finite.mpr hFinite
  have hCenter := (centeredSubGaussianPsiTwoNorm hSub).2
  have hMean : (∫ ω, X ω ∂μ) = (∫ ω, Z ω ∂μ) - m := by
    dsimp [X]
    rw [integral_sub hZInt (integrable_const m)]
    simp
  have hCenterEq : (fun ω => X ω - ∫ η, X η ∂μ) =
      (fun ω => Z ω - ∫ η, Z η ∂μ) := by
    funext ω
    rw [hMean]
    dsimp [X]
    ring
  rw [hCenterEq] at hCenter
  have hScale : (1 + 32 * Real.exp 1) * ((4096 * Real.exp 1) * K) ≤ C * L := by
    calc
      (1 + 32 * Real.exp 1) * ((4096 * Real.exp 1) * K) =
          ((1 + 32 * Real.exp 1) * (4096 * Real.exp 1)) * K := by ring
      _ ≤ ((1 + 32 * Real.exp 1) * (4096 * Real.exp 1)) * (S * (4 * L)) :=
        mul_le_mul_of_nonneg_left hKbound (by positivity)
      _ = C * L := by dsimp [C]; ring
  refine ⟨hZInt, ?_⟩
  calc
    PsiTwoNorm μ (fun ω => Z ω - ∫ η, Z η ∂μ) ≤
        ENNReal.ofReal (1 + 32 * Real.exp 1) * PsiTwoNorm μ X := hCenter
    _ ≤ ENNReal.ofReal (1 + 32 * Real.exp 1) *
          ENNReal.ofReal ((4096 * Real.exp 1) * K) :=
      mul_le_mul_right hGauge _
    _ = ENNReal.ofReal ((1 + 32 * Real.exp 1) * ((4096 * Real.exp 1) * K)) :=
      (ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + 32 * Real.exp 1)).symm
    _ ≤ ENNReal.ofReal (C * L) := ENNReal.ofReal_mono hScale

end NumStability.HDP.Scalar.SubGaussian.OneSidedTails

end
