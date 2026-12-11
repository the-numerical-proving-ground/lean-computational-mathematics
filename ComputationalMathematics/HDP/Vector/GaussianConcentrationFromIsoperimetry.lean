import ComputationalMathematics.HDP.Vector.GaussianIsoperimetry
import ComputationalMathematics.HDP.Scalar.GaussianSquareTail
import ComputationalMathematics.HDP.Metric.Concentration
import ComputationalMathematics.HDP.Scalar.Median

/-!
# Gaussian concentration from isoperimetry

The sharp Gaussian profile gives half-set expansion, median tails and an
intrinsic mean-centered psi-two bound with one universal constant.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NumStability.HDP.Vector.GaussianConcentrationFromIsoperimetry
open NumStability.HDP.Vector.GaussianIsoperimetry
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Concentration
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Scalar.LimitTheorems
open NumStability.HDP.Scalar.GaussianSquareTail
open NumStability.HDP.Scalar.GaussianTails

/-- The centered Gaussian half-line has exactly half the probability mass. -/
theorem gaussianReal_real_Iic_zero :
    (gaussianReal 0 1).real (Iic (0 : ℝ)) = 1/2 := by
  have hreflect : standardNormalLaw.real (Iic (0 : ℝ)) =
      standardNormalLaw.real (Ici (0 : ℝ)) := by
    have hmap : standardNormalLaw.map (fun x : ℝ => -x) = standardNormalLaw := by
      simpa [standardNormalLaw] using
        (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    calc
      _ = (standardNormalLaw.map (fun x : ℝ => -x)).real (Iic 0) := by rw [hmap]
      _ = standardNormalLaw.real (Ici 0) := by
        simp only [Measure.real_def, Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => -x)) measurableSet_Iic,
          neg_preimage, neg_Iic, neg_zero]
  have hopen := standardNormalLaw_real_Ioi_eq_Ici (0 : ℝ)
  have hsum := probReal_add_probReal_compl (μ := standardNormalLaw)
    (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))
  have hsum' : standardNormalLaw.real (Iic (0 : ℝ)) +
      standardNormalLaw.real (Ioi (0 : ℝ)) = 1 := by
    simpa only [compl_Iic] using hsum
  change standardNormalLaw.real (Iic (0 : ℝ)) = 1/2
  linarith

/-- The scalar Gaussian tail yields the half-set expansion profile. -/
theorem scalar_gaussian_cap_lower (r : ℝ) (hr : 0 ≤ r) :
    1 - 2 * Real.exp (-(r^2)/2) ≤ (gaussianReal 0 1).real (Iic r) := by
  have ht := standardNormal_twoSidedTail_le r hr
  have htail : standardNormalLaw.real (Ioi r) ≤
      standardNormalLaw.real {x : ℝ | |x| ≥ r} := by
    apply measureReal_mono (h₂ := measure_ne_top standardNormalLaw _)
    intro x hx
    change r ≤ |x|
    exact (mem_Ioi.mp hx).le.trans (le_abs_self x)
  have hsum := probReal_add_probReal_compl (μ := standardNormalLaw)
    (measurableSet_Iic : MeasurableSet (Iic r))
  have hsum' : standardNormalLaw.real (Iic r) + standardNormalLaw.real (Ioi r) = 1 := by
    simpa only [compl_Iic] using hsum
  change 1 - 2 * Real.exp (-(r^2)/2) ≤ standardNormalLaw.real (Iic r)
  linarith

/-- All-set outer half-mass expansion for each positive Gaussian dimension. -/
theorem gaussian_halfSetBlowup_pos (n : ℕ) (hn : 0 < n) :
    HalfSetBlowup (Gamma n) (1/2) := by
  intro A hA r hr
  by_cases hr0 : r = 0
  · subst r
    simp only [sq, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact (by norm_num : (1:ℝ)-2 ≤ 0).trans (measureReal_nonneg)
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hz : standardGaussianCapValue 0 = ENNReal.ofReal (1/2 : ℝ) := by
    rw [standardGaussianCapValue, ← gaussianReal_real_Iic_zero]
    exact (ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) _)).symm
  have hmass : standardGaussianCapValue 0 ≤ Gamma n A := by
    rw [hz]
    have h := ENNReal.ofReal_le_ofReal hA
    simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (Gamma n) A)] using h
  have hp := gaussian_profile n hn A 0 r hrp hmass
  have hpr : (gaussianReal 0 1).real (Iic r) ≤
      (Gamma n).real (closedRadiusNeighborhood A r) := by
    apply ENNReal.toReal_mono (measure_ne_top (Gamma n) _)
    simpa only [zero_add, standardGaussianCapValue] using hp
  have hscalar := scalar_gaussian_cap_lower r hr
  have heq : -((1/2 : ℝ)*r^2) = -(r^2)/2 := by ring
  rw [heq]
  exact hscalar.trans hpr

/-- A subsingleton probability space has trivial half-set expansion. This
supplies dimension zero without invoking an asymptotic concentration theorem. -/
@[nolint unusedArguments]
theorem halfSetBlowup_of_subsingleton
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [Subsingleton α] (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    HalfSetBlowup μ c := by
  intro A hA r hr
  have hne : A.Nonempty := by
    by_contra h
    have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp only [he, measureReal_empty] at hA
    norm_num at hA
  obtain ⟨y, hy⟩ := hne
  have he : closedRadiusNeighborhood A r = univ := by
    ext x
    simp only [mem_univ, iff_true]
    refine ⟨y, hy, ?_⟩
    simpa only [Subsingleton.elim x y, dist_self] using hr
  rw [he, probReal_univ]
  have hexp := (Real.exp_pos (-(c*r^2))).le
  linarith

/-- Genuine Gaussian half-set blowup includes the zero-dimensional singleton. -/
theorem gaussian_halfSetBlowup (n : ℕ) : HalfSetBlowup (Gamma n) (1/2) := by
  by_cases hn : 0 < n
  · exact gaussian_halfSetBlowup_pos n hn
  · have hn0 : n = 0 := by omega
    subst n
    exact halfSetBlowup_of_subsingleton (Gamma 0) (1/2)

/-- One universal constant, integrability, and the intrinsic mean-centered
psi-two estimate, deduced from the isoperimetric profile and a measurable median.
All finite dimensions and zero Lipschitz scale are retained. -/
theorem gaussian_lipschitz_mean_psiTwo_from_isoperimetry :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : E n → ℝ) (L : ℝ≥0),
      LipschitzWith L f →
      Integrable f (Gamma n) ∧
        PsiTwoNorm (Gamma n) (fun x => f x - ∫ y, f y ∂Gamma n) ≤
          ENNReal.ofReal (C * (L : ℝ)) := by
  refine ⟨meanPsiTwoFactor (1/2), meanPsiTwoFactor_pos (by norm_num), ?_⟩
  intro n f L hf
  obtain ⟨M, hM⟩ := NumStability.HDP.Scalar.exists_median_of_measurable
    (Gamma n) hf.continuous.measurable
  exact mean_psiTwo_from_half_set (by norm_num : (0:ℝ) < 1/2)
    (gaussian_halfSetBlowup n) hf M hM

end NumStability.HDP.Vector.GaussianConcentrationFromIsoperimetry
