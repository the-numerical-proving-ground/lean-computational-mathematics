import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionSphereSwapCoordinates.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionSphereSwap.Contract

/-! # Proof of the exchange statement with lengths in coordinates

The coordinate length `projectedLength n A z` equals the Euclidean norm of the projected vector,
so the statement follows from the same statement written with Euclidean norms.
-/

noncomputable section
universe u v
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NumStability.HDP.Contract.ProjectionSphereSwapCoordinates

open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.EuclideanProjection

/-- The Borel σ-algebra on rank-`m` projection matrices, from the matrix entries. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

theorem projectedLength_eq (n : ℕ) (A : RealMatrix n) (z : Euclidean n) :
    projectedLength n A z = ‖projectedVector n A z‖ := by
  rw [NumStability.HDP.ProjectorMatrixEquivalence.projectedVector_eq]
  change _ = ‖WithLp.toLp 2 (Matrix.mulVec A (WithLp.ofLp z))‖
  rw [EuclideanSpace.norm_eq]
  simp only [projectedLength, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]

theorem contract : Statement.{u,v} := by
  intro n m hn hmn Ω _ μ _ E hE hMap
  have hval : @Measurable (Grassmannian n m) (RealMatrix n) (grassmannBorel n m)
      (matrixBorel n) Subtype.val := comap_measurable _
  rw [matrixBorel, ← BorelSpace.measurable_eq] at hval
  have hMeas := hval.comp hE
  have hold := ProjectionSphereSwap.contract.{u,v} n m hn hmn Ω μ E hE
    ⟨hMeas.aemeasurable, hMap⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [projectedLength_eq] using hold.1
  · simpa only [projectedLength_eq, rmsEquality, projectionBand,
      ProjectionSphereSwap.rmsEquality, ProjectionSphereSwap.projectionBand] using hold.2.1
  · intro z hz P₀ Ω' _ ν _ Z hZ hZlaw
    simpa only [projectedLength_eq] using hold.2.2 z hz P₀ Ω' ν Z hZ ⟨hZ.aemeasurable, hZlaw⟩

end NumStability.HDP.Contract.ProjectionSphereSwapCoordinates
