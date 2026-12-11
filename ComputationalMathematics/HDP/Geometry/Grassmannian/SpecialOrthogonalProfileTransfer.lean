import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalOrbitMetric
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law

/-!
# Conditional special-orthogonal to Grassmannian mean profiles

One entire canonical SO mean/PsiTwo dimension profile is an explicit premise.
The actual 2-Lipschitz orbit and full canonical Haar law transfer it to a
Grassmannian profile with twice the coefficient, in every positive ambient
dimension and every rank from zero to full rank.

The optimal constants are literal attained infima of nonnegative admissible
Lipschitz constants. Means, integrability, sub-Gaussianity and the extended
PsiTwo norm transfer to arbitrary measurable full-law realizations. This is a
conditional transfer theorem; it does not establish the SO analytic profile or
an unconditional Grassmannian concentration theorem.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.ProfileTransfer
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- The Frobenius distance on special orthogonal matrices. -/
local instance soMetric (n : ℕ) : MetricSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on special orthogonal matrices. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusBorel n
local instance soBorel (n : ℕ) : BorelSpace (Frobenius.SpecialOrthogonal n) :=
  ⟨Frobenius.frobeniusBorel_eq n⟩
/-- The projection distance on `m`-dimensional subspaces of `ℝⁿ`. -/
local instance grassMetric (n m : ℕ) : MetricSpace (Grassmannian n m) :=
  ProjectionMetric.grassmannMetric n m
/-- The relative Borel σ-algebra on `m`-dimensional subspaces of `ℝⁿ`. -/
local instance grassMeasurable (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  grassmannBorel n m
local instance grassBorel (n m : ℕ) : BorelSpace (Grassmannian n m) :=
  ⟨(ProjectionMetric.grassmannMetric_borel n m).symm⟩

/-- One canonical SO mean/PsiTwo dimension profile. C is independent of every
positive dimension and every finite intrinsic-Lipschitz observable. This is a
whole conditional hypothesis, not a profile assertion or pointwise callback. -/
def CanonicalSOMeanPsiTwoProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ g : Frobenius.SpecialOrthogonal n → ℝ,
    (nonnegativeAdmissible g).Nonempty →
      Integrable g (Frobenius.probabilityHaar n) ∧
      IsSubGaussian (Frobenius.probabilityHaar n)
        (fun A => g A - ∫ B, g B ∂Frobenius.probabilityHaar n) ∧
      PsiTwoNorm (Frobenius.probabilityHaar n)
        (fun A => g A - ∫ B, g B ∂Frobenius.probabilityHaar n) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible g) / Real.sqrt n)

/-- Full-law realized Grassmannian profile. The metric is the actual projector
operator metric. Both extreme ranks and dimension1 remain in the quantifiers. -/
def FullLawGrassmannMeanPsiTwoProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (hmn : m ≤ n),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → Grassmannian n m), Measurable E →
      HasLaw E (CanonicalLaw.intrinsicLaw n m hmn) P →
      ∀ f : Grassmannian n m → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (E ω)
        Integrable Y P ∧
        IsSubGaussian P (fun ω => Y ω - ∫ z, Y z ∂P) ∧
        PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible f) / Real.sqrt n)

/-- The literal attained optimum of the orbit pullback is bounded by twice
the literal Grassmannian optimum, including empty/singleton metric domains. -/
theorem orbit_pullback_optimal (n m : ℕ) (hmn : m ≤ n)
    (f : Grassmannian n m → ℝ) (hne : (nonnegativeAdmissible f).Nonempty) :
    (nonnegativeAdmissible
      (fun A : Frobenius.SpecialOrthogonal n => f (act n m A (reference n m hmn)))).Nonempty ∧
      sInf (nonnegativeAdmissible
        (fun A : Frobenius.SpecialOrthogonal n => f (act n m A (reference n m hmn)))) ≤
          2 * sInf (nonnegativeAdmissible f) := by
  let K : NNReal := ⟨sInf (nonnegativeAdmissible f),
    sInf_nonnegativeAdmissible_nonneg f hne⟩
  have hf : LipschitzWith K f := lipschitzWith_sInf_nonnegativeAdmissible f hne
  have hπ := orbit_lipschitzWith_two n m hmn
  have hadm : 2 * sInf (nonnegativeAdmissible f) ∈ nonnegativeAdmissible
      (fun A : Frobenius.SpecialOrthogonal n => f (act n m A (reference n m hmn))) := by
    refine ⟨mul_nonneg (by norm_num) (sInf_nonnegativeAdmissible_nonneg f hne), ?_⟩
    intro A B
    calc
      _ ≤ sInf (nonnegativeAdmissible f) *
          dist (act n m A (reference n m hmn)) (act n m B (reference n m hmn)) :=
        hf.dist_le_mul _ _
      _ ≤ sInf (nonnegativeAdmissible f) * (2 * dist A B) :=
        mul_le_mul_of_nonneg_left (hπ.dist_le_mul A B)
          (sInf_nonnegativeAdmissible_nonneg f hne)
      _ = _ := by ring
  exact ⟨⟨_, hadm⟩, sInf_nonnegativeAdmissible_le hadm⟩

/-- The whole SO profile conditionally yields the canonical Grassmannian
mean profile with coefficient2C. Full Haar orbit law supplies the measure
transport; no concentration predicate on the Grassmannian is an input. -/
theorem conditional_canonical_mean_profile_transfer (C : ℝ) (hC : 0 ≤ C)
    (hSO : CanonicalSOMeanPsiTwoProfile C)
    (n : ℕ) (hn : 0 < n) (m : ℕ) (hmn : m ≤ n)
    (f : Grassmannian n m → ℝ) (hne : (nonnegativeAdmissible f).Nonempty) :
    Integrable f (CanonicalLaw.intrinsicLaw n m hmn) ∧
      IsSubGaussian (CanonicalLaw.intrinsicLaw n m hmn)
        (fun E => f E - ∫ F, f F ∂CanonicalLaw.intrinsicLaw n m hmn) ∧
      PsiTwoNorm (CanonicalLaw.intrinsicLaw n m hmn)
        (fun E => f E - ∫ F, f F ∂CanonicalLaw.intrinsicLaw n m hmn) ≤
          ENNReal.ofReal ((2 * C) * sInf (nonnegativeAdmissible f) / Real.sqrt n) := by
  let μ := Frobenius.probabilityHaar n
  let ν := CanonicalLaw.intrinsicLaw n m hmn
  let π : Frobenius.SpecialOrthogonal n → Grassmannian n m :=
    fun A => act n m A (reference n m hmn)
  let g : Frobenius.SpecialOrthogonal n → ℝ := fun A => f (π A)
  have hπmeas : Measurable π := orbit_intrinsic_measurable n m hmn
  have hπ : HasLaw π ν μ := ⟨hπmeas.aemeasurable, map_soHaar_orbit_intrinsic n m hn hmn⟩
  obtain ⟨hgne, hopt⟩ := orbit_pullback_optimal n m hmn f hne
  obtain ⟨hIntSO, _, hBoundSO⟩ := hSO n hn g hgne
  have hfmeas : Measurable f :=
    (lipschitzWith_sInf_nonnegativeAdmissible f hne).continuous.measurable
  have hInt : Integrable f ν :=
    ((hπ.measurePreserving hπmeas).integrable_comp hfmeas.aestronglyMeasurable).mp hIntSO
  have hmean : (∫ A, g A ∂μ) = ∫ E, f E ∂ν :=
    hπ.integral_comp hfmeas.aestronglyMeasurable
  have hgauge : PsiTwoNorm μ (fun A => g A - ∫ B, g B ∂μ) =
      PsiTwoNorm ν (fun E => f E - ∫ F, f F ∂ν) := by
    change PsiTwoNorm μ (fun A => f (π A) - ∫ B, g B ∂μ) = _
    rw [hmean]
    exact psiTwoNorm_comp_hasLaw hπmeas hπ (hfmeas.sub measurable_const)
  have hBound : PsiTwoNorm ν (fun E => f E - ∫ F, f F ∂ν) ≤
      ENNReal.ofReal ((2 * C) * sInf (nonnegativeAdmissible f) / Real.sqrt n) := by
    rw [← hgauge]
    apply hBoundSO.trans
    apply ENNReal.ofReal_mono
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := mul_le_mul_of_nonneg_left hopt hC
    nlinarith
  have : IsProbabilityMeasure ν := inferInstance
  have hSub : IsSubGaussian ν (fun E => f E - ∫ F, f F ∂ν) :=
    (isSubGaussian_iff_psiTwoNorm_finite).2 (lt_of_le_of_lt hBound ENNReal.ofReal_lt_top)
  exact ⟨hInt, hSub, hBound⟩

/-- The canonical result transports to every measurable full-law realization
on any probability space. Optimal constants remain those of the intrinsic
function f, before realization by E. -/
theorem conditional_full_law_mean_profile_transfer (C : ℝ) (hC : 0 ≤ C)
    (hSO : CanonicalSOMeanPsiTwoProfile C) :
    FullLawGrassmannMeanPsiTwoProfile.{u} (2 * C) := by
  intro n hn m hmn Ω _ P _ E hE hLaw f hne
  let ν := CanonicalLaw.intrinsicLaw n m hmn
  obtain ⟨hInt, _, hBound⟩ := conditional_canonical_mean_profile_transfer C hC hSO n hn m hmn f hne
  have hfmeas : Measurable f :=
    (lipschitzWith_sInf_nonnegativeAdmissible f hne).continuous.measurable
  have hYint : Integrable (fun ω => f (E ω)) P :=
    (hLaw.measurePreserving hE).integrable_comp_of_integrable hInt
  have hmean : (∫ ω, f (E ω) ∂P) = ∫ F, f F ∂ν :=
    hLaw.integral_comp hfmeas.aestronglyMeasurable
  have hYbound : PsiTwoNorm P (fun ω => f (E ω) - ∫ z, f (E z) ∂P) ≤
      ENNReal.ofReal ((2 * C) * sInf (nonnegativeAdmissible f) / Real.sqrt n) := by
    rw [hmean, psiTwoNorm_comp_hasLaw hE hLaw (hfmeas.sub_const _)]
    exact hBound
  have hYsub : IsSubGaussian P (fun ω => f (E ω) - ∫ z, f (E z) ∂P) :=
    (isSubGaussian_iff_psiTwoNorm_finite).2 (lt_of_le_of_lt hYbound ENNReal.ofReal_lt_top)
  exact ⟨hYint, hYsub, hYbound⟩

/-- Existence of an absolute genuine SO profile conditionally gives existence
of an absolute realized Grassmannian profile, retaining all rank endpoints. -/
theorem exists_full_law_grassmann_profile_of_so_profile
    (hSO : ∃ C : ℝ, 0 < C ∧ CanonicalSOMeanPsiTwoProfile C) :
    ∃ D : ℝ, 0 < D ∧ FullLawGrassmannMeanPsiTwoProfile.{u} D := by
  obtain ⟨C, hC, hProfile⟩ := hSO
  exact ⟨2 * C, mul_pos (by norm_num) hC,
    conditional_full_law_mean_profile_transfer C hC.le hProfile⟩

end NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.ProfileTransfer
end
