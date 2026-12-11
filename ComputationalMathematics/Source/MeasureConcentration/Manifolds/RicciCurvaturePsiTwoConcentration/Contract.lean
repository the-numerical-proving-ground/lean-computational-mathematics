import ComputationalMathematics.Source.MeasureConcentration.Manifolds.RicciCurvaturePsiTwoConcentration.Signature
import ComputationalMathematics.Geometry.Manifold.RiemannianIntrinsicPsiTwoLaw

/-!
# Concentration on manifolds with positive Ricci curvature, `ψ₂` form: proof

This is `NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwoLaw.intrinsic_psiTwo_full_law`,
with constant `intrinsicPsiTwoConstant`, for every compact connected Riemannian manifold of
every dimension, including zero.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwo
open NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwoLaw
namespace NumStability.HDP.Contract.RicciCurvaturePsiTwoConcentration

theorem contract : Statement := by
  unfold Statement
  refine ⟨intrinsicPsiTwoConstant,intrinsicPsiTwoConstant_pos,?_⟩
  intro n M topology chart manifold hausdorff countable compact nonempty connected measurable borel g
  dsimp only
  intro hc Ω measurableOmega P probability X hX hLaw f hne
  exact intrinsic_psiTwo_full_law g (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
    P X hX hLaw.map_eq f hne hc

end NumStability.HDP.Contract.RicciCurvaturePsiTwoConcentration
