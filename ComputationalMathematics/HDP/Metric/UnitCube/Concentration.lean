import ComputationalMathematics.HDP.Metric.UnitCube.Basic
import ComputationalMathematics.HDP.Probability.GaussianCDFLipschitz
import ComputationalMathematics.HDP.Probability.GaussianCDFTransform
import ComputationalMathematics.HDP.Vector.GaussianLipschitz
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Dimension-free concentration on the Euclidean unit cube

The actual nonexpansive Gaussian CDF map transports the full joint law. Finite
means and centered sub-Gaussian bounds transfer to intrinsic cube functions and
arbitrary measurable realizations using the fixed nonexpansive clipping map.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace NumStability.HDP.Metric.UnitCube.Concentration

open NumStability.HDP.Probability.GaussianCDFLipschitz
open NumStability.HDP.Metric.UnitCube

/-- The actual joint uniform cube law is supported on the closed cube. -/
lemma uniform_cube_support (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1))).map
      (WithLp.toLp 2), ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1 := by
  have hpi : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1)),
      ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1 := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n =>
      (volume : Measure ℝ).restrict (Icc 0 1)) i).ae (ae_restrict_mem measurableSet_Icc)
  apply (ae_map_iff ((WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable) ?_).mpr
  · exact hpi
  · have hc (i : Fin n) : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) := by fun_prop
    simpa only [ofPred_forall, ofPred_and] using
      MeasurableSet.iInter (fun i : Fin n =>
        (isClosed_le continuous_const (hc i)).measurableSet.inter
          (isClosed_le (hc i) continuous_const).measurableSet)

/-- The full uniform product law, transported to the Euclidean carrier. -/
def uniformLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1))).map (WithLp.toLp 2)

/-- The actual coordinate CDF map sends the Euclidean Gaussian to the joint uniform law. -/
lemma map_gaussian_coordinateMap (n : ℕ) :
    (NumStability.standardGaussianEuclideanMeasure n).map (coordinateMap n) = uniformLaw n := by
  have hm := congrArg (fun μ : Measure (Fin n → ℝ) => μ.map (WithLp.toLp 2))
    (NumStability.HDP.Probability.GaussianCDFTransform.standardGaussian_cdf_pi_map_uniform n)
  have hpi : Measurable (fun x : Fin n → ℝ => fun i => cdf (gaussianReal 0 1) (x i)) := by
    apply Measurable.of_eval
    intro i
    exact lipschitzWith_standardGaussian_cdf.continuous.measurable.comp (measurable_pi_apply i)
  have hvec : Measurable (coordinateMap n) := (lipschitzWith_coordinateMap n).continuous.measurable
  rw [Measure.map_map (WithLp.measurable_toLp 2 _) hpi] at hm
  rw [NumStability.standardGaussianEuclideanMeasure, Measure.map_map hvec
    (WithLp.measurable_toLp 2 _)]
  exact hm

open NumStability.HDP.Scalar.SubGaussian

/-- One dimension-free constant bounds the centered intrinsic sub-Gaussian norm of every ambient Lipschitz function. -/
lemma exists_universal_ambient_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0),
      LipschitzWith L f → Integrable f (uniformLaw n) ∧
      PsiTwoNorm (uniformLaw n) (fun x => f x - ∫ y, f y ∂uniformLaw n) ≤
        ENNReal.ofReal (D * (L : ℝ)) := by
  obtain ⟨D, hD, hg⟩ := NumStability.HDP.Vector.GaussianLipschitz.gaussian_lipschitz_mean_psiTwo
  refine ⟨D, hD, ?_⟩
  intro n f L hf
  have hT : Measurable (coordinateMap n) := (lipschitzWith_coordinateMap n).continuous.measurable
  have hLaw : HasLaw (coordinateMap n) (uniformLaw n)
      (NumStability.standardGaussianEuclideanMeasure n) := ⟨hT.aemeasurable, map_gaussian_coordinateMap n⟩
  have hcomp : LipschitzWith L (fun x => f (coordinateMap n x)) := by
    simpa only [mul_one] using! hf.comp (lipschitzWith_coordinateMap n)
  obtain ⟨hi, hb⟩ := hg n _ L hcomp
  have hu : Integrable f (uniformLaw n) := by
    rw [← hLaw.map_eq]
    exact (integrable_map_measure hf.continuous.measurable.aestronglyMeasurable hT.aemeasurable).mpr hi
  have hmean : (∫ x, f (coordinateMap n x) ∂NumStability.standardGaussianEuclideanMeasure n) =
      ∫ x, f x ∂uniformLaw n := hLaw.integral_comp hf.continuous.measurable.aestronglyMeasurable
  refine ⟨hu, ?_⟩
  rw [hmean, psiTwoNorm_comp_hasLaw (f := fun x => f x - ∫ y, f y ∂uniformLaw n)
    hT hLaw (hf.continuous.measurable.sub measurable_const)] at hb
  exact hb

/-- Every intrinsic cube Lipschitz function and measurable uniform realization inherits the same universal bound, including zero scale. -/
lemma exists_universal_realization_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable X → HasLaw X (uniformLaw n) P →
      ∀ (f : Cube n → ℝ) (L : ℝ≥0), LipschitzWith L f →
        (∀ᵐ ω ∂P, (clip (X ω) : EuclideanSpace ℝ (Fin n)) = X ω) ∧
        Integrable (fun ω => f (clip (X ω))) P ∧
        IsSubGaussian P (fun ω => f (clip (X ω)) - ∫ η, f (clip (X η)) ∂P) ∧
        PsiTwoNorm P (fun ω => f (clip (X ω)) - ∫ η, f (clip (X η)) ∂P) ≤
          ENNReal.ofReal (D * (L : ℝ)) := by
  obtain ⟨D, hD, hbound⟩ := exists_universal_ambient_bound
  refine ⟨D, hD, ?_⟩
  intro n Ω _ P _ X hX hLaw f L hf
  let F := fun x => f (clip x)
  have hF : LipschitzWith L F := by
    simpa only [mul_one] using! hf.comp (lipschitzWith_clip n)
  obtain ⟨hi, hb⟩ := hbound n F L hF
  have hp : MeasurePreserving X P (uniformLaw n) := ⟨hX, hLaw.map_eq⟩
  have hmean : (∫ ω, F (X ω) ∂P) = ∫ x, F x ∂uniformLaw n :=
    hLaw.integral_comp hF.continuous.measurable.aestronglyMeasurable
  have hpsi : PsiTwoNorm P (fun ω => F (X ω) - ∫ η, F (X η) ∂P) ≤
      ENNReal.ofReal (D * (L : ℝ)) := by
    rw [hmean, psiTwoNorm_comp_hasLaw (f := fun x => F x - ∫ y, F y ∂uniformLaw n)
      hX hLaw (hF.continuous.measurable.sub measurable_const)]
    exact hb
  have hs : ∀ᵐ ω ∂P, ∀ i, (0 : ℝ) ≤ X ω i ∧ X ω i ≤ 1 := by
    have h := uniform_cube_support n
    change ∀ᵐ x ∂uniformLaw n, ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1 at h
    rw [← hLaw.map_eq] at h
    exact ae_of_ae_map hLaw.aemeasurable h
  refine ⟨?_, hp.integrable_comp_of_integrable hi, ?_, hpsi⟩
  · filter_upwards [hs] with ω hω
    exact coe_clip_eq_self (X ω) hω
  · exact isSubGaussian_iff_psiTwoNorm_finite.mpr (hpsi.trans_lt ENNReal.ofReal_lt_top)

end NumStability.HDP.Metric.UnitCube.Concentration
