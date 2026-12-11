import ComputationalMathematics.HDP.Metric.Sphere.Concentration
import ComputationalMathematics.HDP.Metric.Concentration
import ComputationalMathematics.HDP.Scalar.Median
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law

/-!
# Intrinsic concentration for Lipschitz functions on Euclidean spheres

Actual spherical half-set expansion supplies the geometric premise; medians exist
for every Lipschitz function. Uniform constants precede all parameters, including
the choice of probability space and measurable realization of the uniform law.
-/
noncomputable section
namespace NumStability.HDP.Metric.Sphere.Concentration
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Concentration
open NumStability.HDP.Scalar.SubGaussian
open scoped NNReal ENNReal

/-- Actual half-set geometry gives intrinsic concentration at a universal scale. -/
theorem canonical_sphere_mean_psiTwo :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
      (f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ) (L : ℝ≥0),
      LipschitzWith L f →
        Integrable f (sqrtDimensionArea n hn) ∧
        PsiTwoNorm (sqrtDimensionArea n hn)
          (fun x => f x - ∫ y, f y ∂(sqrtDimensionArea n hn)) ≤
          ENNReal.ofReal (C * (L : ℝ)) := by
  obtain ⟨c,hc,hB⟩ := Concentration.sqrt_dimension_sphere_blowup
  refine ⟨meanPsiTwoFactor c,meanPsiTwoFactor_pos hc,?_⟩
  intro n hn f L hf
  let : IsProbabilityMeasure (sqrtDimensionArea n hn) :=
    RadialScaling.area_probability hn (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn)
  obtain ⟨M,hM⟩ := NumStability.HDP.Scalar.exists_median_of_measurable
    (sqrtDimensionArea n hn) hf.continuous.measurable
  exact mean_psiTwo_from_half_set (μ := sqrtDimensionArea n hn) hc (hB n hn) hf M hM

/-- Positive-dimensional spheres have two genuinely distinct antipodal points. -/
theorem radiusSphere_nontrivial (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R) :
    Nontrivial (RadiusSphere (Euclidean n) R) := by
  let i : Fin n := ⟨0,hn⟩
  let x : RadiusSphere (Euclidean n) R :=
    ⟨EuclideanSpace.single i R, by simp [PiLp.norm_single,abs_of_pos hR]⟩
  let y : RadiusSphere (Euclidean n) R :=
    ⟨-x.val, by rw [norm_neg,x.property]⟩
  refine ⟨⟨x,y,?_⟩⟩
  intro hxy
  have hi := congrArg (fun z : RadiusSphere (Euclidean n) R => z.val i) hxy
  have hz : R = -R := by simpa [x,y] using hi
  linarith

/-- Literal real-infimum form with a constant before every dimension and function. -/
theorem canonical_sphere_mean_psiTwo_sInf :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
      (f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ),
      (realLipschitzConstants f).Nonempty →
        Integrable f (sqrtDimensionArea n hn) ∧
        PsiTwoNorm (sqrtDimensionArea n hn)
          (fun x => f x - ∫ y, f y ∂(sqrtDimensionArea n hn)) ≤
          ENNReal.ofReal (C * sInf (realLipschitzConstants f)) := by
  obtain ⟨c,hc,hB⟩ := Concentration.sqrt_dimension_sphere_blowup
  refine ⟨meanPsiTwoFactor c,meanPsiTwoFactor_pos hc,?_⟩
  intro n hn f hf
  let : IsProbabilityMeasure (sqrtDimensionArea n hn) :=
    RadialScaling.area_probability hn (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn)
  let := radiusSphere_nontrivial n hn (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn)
  obtain ⟨L,hL⟩ := hf
  have hLip : LipschitzWith (⟨L,realLipschitzConstant_nonneg hL⟩ : ℝ≥0) f :=
    LipschitzWith.of_dist_le_mul hL
  obtain ⟨M,hM⟩ := NumStability.HDP.Scalar.exists_median_of_measurable
    (sqrtDimensionArea n hn) hLip.continuous.measurable
  exact mean_psiTwo_from_half_set_sInf (μ := sqrtDimensionArea n hn) hc (hB n hn) ⟨L,hL⟩ M hM
/-- Full random-variable form: every measurable uniform realization on every
probability space, intrinsic f on the sphere, and the literal real-infimum norm. -/
theorem sphere_mean_psiTwo_sInf_all_realizations :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
      Measurable X → HasLaw X (sqrtDimensionArea n hn) P →
      ∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
      (realLipschitzConstants f).Nonempty →
        Integrable (fun ω => f (X ω)) P ∧
        PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
          ENNReal.ofReal (C * sInf (realLipschitzConstants f)) := by
  obtain ⟨C,hC,hbound⟩ := canonical_sphere_mean_psiTwo_sInf
  refine ⟨C,hC,?_⟩
  intro n hn Ω _ P _ X hX hLaw f hf
  let := radiusSphere_nontrivial n hn (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn)
  obtain ⟨L,hL⟩ := hf
  have hLip : LipschitzWith (⟨L,realLipschitzConstant_nonneg hL⟩ : ℝ≥0) f :=
    LipschitzWith.of_dist_le_mul hL
  have hfmeas := hLip.continuous.measurable
  have hpres : MeasurePreserving X P (sqrtDimensionArea n hn) := ⟨hX,hLaw.map_eq⟩
  obtain ⟨hInt,hgauge⟩ := hbound n hn f ⟨L,hL⟩
  have hmean : (∫ z, f (X z) ∂P) = ∫ y, f y ∂(sqrtDimensionArea n hn) :=
    hLaw.integral_comp hfmeas.aestronglyMeasurable
  refine ⟨hpres.integrable_comp_of_integrable hInt,?_⟩
  rw [hmean,psiTwoNorm_comp_hasLaw (f := fun y => f y - ∫ y, f y ∂(sqrtDimensionArea n hn))
    hX hLaw (hfmeas.sub measurable_const)]
  exact hgauge

end NumStability.HDP.Metric.Sphere.Concentration
