import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianSpanMatrixRange.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.GaussianSpan

/-!
# Proof of the law of the range of a Gaussian matrix

Invariance of the Gaussian matrix law under orthogonal transformations, measurability of the
range map on matrices of every rank, and uniqueness of the orthogonally invariant probability on
subspaces give the law of the range and its almost-sure dimension. A matrix without columns has
zero range, the range of a square Gaussian matrix is almost surely the whole space, and the
range of `U G` is measurable as the image of the range of `G` under `U`.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.GaussianSpanMatrixRange
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.GaussianSpan
attribute [local instance] matrixMeasurableSpace ambientBorel

theorem contract : Statement.{u} := by
  intro n m hmn Ω _ P _ G hGMeas hG
  obtain ⟨hi, hl, hr, hrot⟩ :=
    realization_image_canonical_rank_rotation n m hmn P G hGMeas hG
  refine ⟨hi, hl, hr, ?_, ?_, ?_⟩
  · intro hm
    subst m
    intro o
    exact image_zero_columns n (G o)
  · intro hm
    subst m
    exact ae_image_full_of_hasLaw hG
  · intro U
    obtain ⟨hcov, hrotLaw, hsubLaw⟩ := hrot U
    refine ⟨hcov, ?_, hrotLaw, hsubLaw⟩
    have heq : (fun o => imageSubspace n m (rotateMatrix n m U (G o))) =
        (fun o => rotateSubspace n U (imageSubspace n m (G o))) := funext hcov
    rw [heq]
    exact (measurable_rotateSubspace n U).comp hi

end NumStability.HDP.Contract.GaussianSpanMatrixRange
