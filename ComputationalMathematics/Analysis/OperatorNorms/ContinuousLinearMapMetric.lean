import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The metric on the normed ring of continuous endomorphisms

The ring structure on continuous endomorphisms inherits the operator norm.
These identities expose the exact inherited norm and distance, so comparisons
with operator-action formulas do not depend on choosing a different instance.
-/

noncomputable section
namespace NumStability

/-- The endomorphism-ring norm is the induced operator norm. -/
theorem continuousLinearMap_endomorphismRing_norm_eq_opNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) :
    letI : NormedRing (E →L[ℝ] E) := ContinuousLinearMap.toNormedRing
    ‖A‖ = ContinuousLinearMap.opNorm A := by
  rfl

/-- The endomorphism-ring distance is the operator norm of the difference. -/
theorem continuousLinearMap_endomorphismRing_dist_eq_opNorm_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) :
    letI : NormedRing (E →L[ℝ] E) := ContinuousLinearMap.toNormedRing
    dist A B = ContinuousLinearMap.opNorm (A - B) := by
  exact dist_eq_norm A B

end NumStability
