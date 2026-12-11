import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianSpanRotation.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianSpanColumnGenerators.Contract

/-! # Proof of the coordinate rotation form of the Gaussian column span law

The coordinate product `rotatedVector n U x` is the linear map of `U` applied to `x`, so
membership in the column span of `U G` is membership in the image under `U` of the column span
of `G`. The remaining clauses are those of the column-span statement.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NumStability.HDP.Contract.GaussianSpanRotation

open GaussianSpanColumnGenerators (columnSpan)
open NumStability.HDP.RealSubspace (rotateSubspace)
attribute [local instance] matrixMeasurableSpace ambientBorel

theorem rotatedVector_eq (n : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rotatedVector n U x = Matrix.toEuclideanLin U.val x := by
  change _ = Matrix.toLpLin 2 2 U.val x
  rw [Matrix.toLpLin_apply]
  rfl

theorem contract : Statement.{u} := by
  intro n m hmn Ω _ P _ G hG hMap
  obtain ⟨hMeas, hLaw, hRank, hEmpty, hFull, hrot⟩ :=
    GaussianSpanColumnGenerators.contract.{u} n m hmn Ω P G hG hMap
  refine ⟨hMeas, hLaw, hRank, hEmpty, hFull, ?_⟩
  intro U
  obtain ⟨hEq, hMeasRot, hRotLaw, _⟩ := hrot U
  refine ⟨?_, hMeasRot, hRotLaw⟩
  intro ω y
  rw [hEq ω, rotateSubspace, Submodule.mem_map]
  simp only [rotatedVector_eq]

end NumStability.HDP.Contract.GaussianSpanRotation
