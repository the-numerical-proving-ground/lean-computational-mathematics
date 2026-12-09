import ComputationalMathematics.Analysis.TestMatrices.RandomSVD.StewartMeasurability
import ComputationalMathematics.Source.RandomMatrixModels.OrthogonalInvariance.GaussianQRInvariantLaws.StewartHaar.Stewart

/-!
Relocated from the historical wave owners the related development under the R09/R10 completion waves; source-tier destination per the reviewed route ledger.
-/

namespace NumStability

open MeasureTheory ProbabilityTheory

open scoped BigOperators

private local instance instMeasurableSpaceRSqMat_relocated_HaarConclusion (n : ℕ) : MeasurableSpace (RSqMat n) := MeasurableSpace.pi

/-- The exact group-level, normalized Haar endpoint of.

The downstream theorem `stewartHaarConclusion` proves this
proposition by a Gaussian/Householder induction and Haar-fiber uniqueness. -/
def StewartHaarConclusion (n : ℕ) : Prop :=
  (stewartOrthogonalGroupLaw n).IsHaarMeasure ∧
    stewartOrthogonalGroupLaw n Set.univ = 1

/-- With normalization already built into the concrete push-forward, the
endpoint is equivalent to its Haar-invariance conjunct. -/
theorem stewartHaarConclusion_iff_isHaarMeasure (n : ℕ) :
    StewartHaarConclusion n ↔
      (stewartOrthogonalGroupLaw n).IsHaarMeasure := by
  simp [StewartHaarConclusion, stewartOrthogonalGroupLaw_univ]

end NumStability
