import ComputationalMathematics.Source.MeasureConcentration.Manifolds.RicciCurvatureConcentration.Signature
import ComputationalMathematics.HDP.Geometry.RiemannianPlainCompact
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.RicciCurvaturePsiTwoConcentration.Contract
import ComputationalMathematics.HDP.Scalar.SubGaussian.SquareExponential

/-!
# Concentration on manifolds with positive Ricci curvature: proof

The Levi-Civita connection and the Riemannian volume are unique, the Ricci constant equals
`completedRicciLowerConstant`, and the Lipschitz constants agree with those of the
Riemannian distance. The statement therefore follows from
`RicciCurvaturePsiTwoConcentration.Statement` together with the
equivalence between `ψ₂` bounds and square-exponential bounds.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v

open Set MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold ENNReal

namespace NumStability.HDP.Contract.RicciCurvatureConcentration

open NumStability.HDP.Geometry.RiemannianPlain
open NumStability.Geometry.Manifold NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.HDP.Metric.LipschitzConstants NumStability.HDP.Scalar.SubGaussian

theorem contract : Statement.{u, v} := by
  obtain ⟨C, hC, hOld⟩ := RicciCurvaturePsiTwoConcentration.contract.{u, v}
  refine ⟨C, hC, ?_⟩
  intro n M _ _ _ _ _ _ _ _ _ _ g
  refine ⟨⟨_, isLeviCivita_riemannianConnection g⟩,
    ⟨_, isRiemannianVolume_selectedChartVolume g⟩, ?_⟩
  intro D vol hD hvol hc Ω _ P _ X hX hmap f hf
  have hvol_eq := isRiemannianVolume_unique g vol _ hvol
    (isRiemannianVolume_selectedChartVolume g)
  have hric := ricciConstant_eq_completedRicciLowerConstant g D hD
  let : MetricSpace M := canonicalMetricSpace g
  have hlip : lipschitzConstants g f = nonnegativeAdmissible f := by
    ext L
    simp only [lipschitzConstants, nonnegativeAdmissible, Set.mem_ofPred_eq, Real.dist_eq,
      distance_eq_canonical, canonicalMetricSpace_dist]
  rw [hric] at hc
  have hlaw : HasLaw X (RiemannianVolumeGluing.normalizedChartVolume g
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))) P :=
    ⟨hX.aemeasurable, by rw [hmap, hvol_eq]; rfl⟩
  obtain ⟨hInt, hSub, hNorm⟩ := hOld n M g hc Ω P X hX hlaw f (by rw [← hlip]; exact hf)
  refine ⟨hInt, ?_⟩
  rw [hlip, hric]
  have hb : 0 ≤ C * sInf (nonnegativeAdmissible f) /
      Real.sqrt (FiniteModelUnitTangentCompactness.completedRicciLowerConstant g) :=
    div_nonneg (mul_nonneg hC.le (le_csInf (by rw [← hlip]; exact hf) fun _ h => h.1))
      (Real.sqrt_nonneg _)
  exact (psiTwoNorm_le_ofReal_iff_squareExponential
    P _ hSub.1 _ hb).mp hNorm

end NumStability.HDP.Contract.RicciCurvatureConcentration
