import ComputationalMathematics.Source.MeasureConcentration.ProductAndConvexMeasures.GaussianPotential.Signature
import ComputationalMathematics.HDP.Vector.GaussianPotential
import ComputationalMathematics.HDP.Vector.GaussianLipschitz
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law

/-!
# The Gaussian measure as a measure with a potential: proof

The density identities come from `NumStability.HDP.Vector.GaussianPotential`, the event
probabilities from `NumStability.HDP.Vector.GaussianDensity`. The dimension-free Gaussian
bound `NumStability.HDP.Vector.GaussianLipschitz.gaussian_lipschitz_mean_psiTwo` is
transferred to every random vector with the Gaussian law, at the optimal Lipschitz constant,
which is attained.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace NumStability.HDP.Contract.GaussianPotential
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

theorem contract : gaussianPotentialStatement.{u} := by
  obtain ⟨C, hC, hGaussian⟩ :=
    NumStability.HDP.Vector.GaussianLipschitz.gaussian_lipschitz_mean_psiTwo
  refine ⟨C, hC, ?_⟩
  intro n
  dsimp only
  have hDensity : NumStability.standardGaussianEuclideanMeasure n =
      (volume : Measure (Euclidean n)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-canonicalPotential n x))) :=
    NumStability.HDP.Vector.GaussianPotential.gaussian_eq_withDensity_exp_neg_potential n
  refine ⟨?_, NumStability.HDP.Vector.GaussianPotential.integrable_exp_neg_potential n,
    NumStability.HDP.Vector.GaussianPotential.integral_exp_neg_potential n,
    NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_isProbabilityMeasure n,
    hDensity, ?_⟩
  · intro x
    constructor
    · have heq : canonicalDensity n x = Real.exp (-canonicalPotential n x) :=
        NumStability.HDP.Vector.GaussianPotential.density_eq_exp_neg_potential n x
      rw [heq]
      exact Real.exp_pos _
    · exact NumStability.HDP.Vector.GaussianPotential.density_eq_exp_neg_potential n x
  · intro Ω _ P _ X hX hLaw
    constructor
    · intro A hA
      constructor
      · calc
          P.real (X ⁻¹' A) =
              NumStability.HDP.Vector.GaussianDensity.normalizingFactor n *
                ∫ x in A, NumStability.HDP.Vector.GaussianDensity.kernel n x ∂volume :=
            NumStability.HDP.Vector.GaussianDensity.hasLaw_real_preimage P n X hX hLaw A hA
          _ = ∫ x in A, NumStability.HDP.Vector.GaussianDensity.density n x ∂volume :=
            (integral_const_mul (NumStability.HDP.Vector.GaussianDensity.normalizingFactor n)
              (NumStability.HDP.Vector.GaussianDensity.kernel n)).symm
          _ = ∫ x in A, Real.exp (-canonicalPotential n x) ∂volume := by
            congr 1
            funext x
            exact NumStability.HDP.Vector.GaussianPotential.density_eq_exp_neg_potential n x
      · rw [← Measure.map_apply hX hA, hLaw.map_eq, hDensity]
        exact withDensity_apply _ hA
    · intro g hne
      let L : ℝ≥0 := ⟨sInf (nonnegativeAdmissible g), sInf_nonnegativeAdmissible_nonneg g hne⟩
      have hg : LipschitzWith L g := lipschitzWith_sInf_nonnegativeAdmissible g hne
      have hcan := hGaussian n g L hg
      have hm : (∫ o, g (X o) ∂P) =
          ∫ x, g x ∂NumStability.standardGaussianEuclideanMeasure n :=
        hLaw.integral_comp hg.continuous.measurable.aestronglyMeasurable
      have hi : Integrable (fun o => g (X o)) P :=
        (hLaw.measurePreserving hX).integrable_comp_of_integrable hcan.1
      have hb : PsiTwoNorm P (fun o => g (X o) - ∫ z, g (X z) ∂P) ≤
          ENNReal.ofReal (C * optimalLipschitzNorm g) := by
        rw [hm, psiTwoNorm_comp_hasLaw
          (f := fun x => g x - ∫ y, g y ∂NumStability.standardGaussianEuclideanMeasure n)
          hX hLaw (hg.continuous.measurable.sub measurable_const)]
        exact hcan.2
      exact ⟨hi, isSubGaussian_iff_psiTwoNorm_finite.mpr (hb.trans_lt ENNReal.ofReal_lt_top), hb⟩

end NumStability.HDP.Contract.GaussianPotential
