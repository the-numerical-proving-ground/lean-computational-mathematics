import ComputationalMathematics.HDP.Geometry.Grassmannian.RankOneSphereLaw
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law

/-!
# Conditional concentration transfer to even sphere observables

The literal attained nonnegative Lipschitz optimum of an even observable's
line factor is at most twice its sphere optimum. A mean-centered psi-two
profile on the actual rank-one Grassmannian therefore gives a profile with
twice its coefficient for even sphere observables under actual unit area.

The Grassmannian profile is an explicit hypothesis. Means, integrability and
the gauge are transported by the full canonical sphere-to-line law.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.RealSubspace.RankOneProjective
open NumStability.HDP.RealSubspace
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
/-- The projection metric on lines in `ℝⁿ`. -/
local instance (n : ℕ) : MetricSpace (Grassmannian n 1) := ProjectionMetric.grassmannMetric n 1
/-- The relative Borel σ-algebra on lines in `ℝⁿ`. -/
local instance (n : ℕ) : MeasurableSpace (Grassmannian n 1) := grassmannBorel n 1
local instance (n : ℕ) : BorelSpace (Grassmannian n 1) :=
  ⟨(ProjectionMetric.grassmannMetric_borel n 1).symm⟩

/-- The descended function has literal attained optimum at most twice the original optimum. -/
theorem even_descends_optimal (n : ℕ) (f : UnitSphere n → ℝ)
    (hne : (nonnegativeAdmissible f).Nonempty)
    (heven : ∀ u, f (antipode u) = f u) :
    ∃ g : Grassmannian n 1 → ℝ, (∀ u, g (toLine n u) = f u) ∧
      (nonnegativeAdmissible g).Nonempty ∧
      sInf (nonnegativeAdmissible g) ≤ 2*sInf (nonnegativeAdmissible f) := by
  let K : NNReal := ⟨sInf (nonnegativeAdmissible f),
    sInf_nonnegativeAdmissible_nonneg f hne⟩
  have hf : LipschitzWith K f := lipschitzWith_sInf_nonnegativeAdmissible f hne
  obtain ⟨g, hg, hglip⟩ := even_lipschitz_descends n K f hf heven
  have hadm : 2*sInf (nonnegativeAdmissible f) ∈ nonnegativeAdmissible g :=
    ⟨mul_nonneg (by norm_num) (sInf_nonnegativeAdmissible_nonneg f hne), hglip.dist_le_mul⟩
  exact ⟨g, hg, ⟨2*sInf (nonnegativeAdmissible f), hadm⟩,
    sInf_nonnegativeAdmissible_le hadm⟩

/-- A Grassmannian mean-gauge profile conditionally transfers to even sphere
observables with factor2. No particular Grassmannian profile is asserted. -/
theorem conditional_even_psiTwo_profile_transfer (C : ℝ) (hC : 0 ≤ C)
    (n : ℕ) (hn : 0 < n)
    (hProfile : ∀ g : Grassmannian n 1 → ℝ,
      (nonnegativeAdmissible g).Nonempty →
        Integrable g (CanonicalLaw.intrinsicLaw n 1 (by omega)) ∧
        PsiTwoNorm (CanonicalLaw.intrinsicLaw n 1 (by omega))
          (fun E => g E-∫ F, g F ∂CanonicalLaw.intrinsicLaw n 1 (by omega)) ≤
            ENNReal.ofReal (C*sInf (nonnegativeAdmissible g)))
    (f : UnitSphere n → ℝ) (hne : (nonnegativeAdmissible f).Nonempty)
    (heven : ∀ u, f (antipode u) = f u) :
    Integrable f (NumStability.HDP.Metric.Sphere.unitArea n) ∧
      PsiTwoNorm (NumStability.HDP.Metric.Sphere.unitArea n)
        (fun u => f u-∫ v, f v ∂NumStability.HDP.Metric.Sphere.unitArea n) ≤
          ENNReal.ofReal ((2*C)*sInf (nonnegativeAdmissible f)) := by
  let μ := NumStability.HDP.Metric.Sphere.unitArea n
  let ν := CanonicalLaw.intrinsicLaw n 1 (show 1 ≤ n by omega)
  have hπ : HasLaw (toLine n) ν μ :=
    ⟨(measurable_toLine n).aemeasurable, map_unitArea_toLine_intrinsic n hn⟩
  obtain ⟨g, hg, hgne, hopt⟩ := even_descends_optimal n f hne heven
  obtain ⟨hInt, hBound⟩ := hProfile g hgne
  have hgmeas : Measurable g :=
    (lipschitzWith_sInf_nonnegativeAdmissible g hgne).continuous.measurable
  have hgf : (fun u => g (toLine n u)) = f := funext hg
  have hFint : Integrable f μ := by
    rw [← hgf]
    exact (hπ.measurePreserving (measurable_toLine n)).integrable_comp_of_integrable hInt
  have hmean : (∫ u, f u ∂μ) = ∫ E, g E ∂ν := by
    rw [← hgf]
    exact hπ.integral_comp hgmeas.aestronglyMeasurable
  have hcenter : (fun u => f u-∫ v, f v ∂μ) =
      (fun u => g (toLine n u)-∫ E, g E ∂ν) := by
    funext u
    rw [hg u, hmean]
  refine ⟨hFint, ?_⟩
  change PsiTwoNorm μ (fun u => f u-∫ v, f v ∂μ) ≤
    ENNReal.ofReal ((2*C)*sInf (nonnegativeAdmissible f))
  rw [hcenter, psiTwoNorm_comp_hasLaw (measurable_toLine n) hπ
    (hgmeas.sub_const _)]
  apply hBound.trans
  apply ENNReal.ofReal_mono
  have h := mul_le_mul_of_nonneg_left hopt hC
  nlinarith

end NumStability.HDP.RealSubspace.RankOneProjective
end
