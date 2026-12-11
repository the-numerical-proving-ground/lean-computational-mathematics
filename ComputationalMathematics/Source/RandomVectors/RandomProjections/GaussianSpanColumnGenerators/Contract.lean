import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianSpanColumnGenerators.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianSpanMatrixRange.Contract

/-! # Proof of the law of the Gaussian column span

The span of the columns of a rectangular matrix equals the range of the associated linear map,
so all claims follow from the statement for the range of a Gaussian matrix,
`GaussianSpanMatrixRange.Statement`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.GaussianSpanColumnGenerators

open GaussianSpanMatrixRange (imageSubspace)
attribute [local instance] matrixMeasurableSpace ambientBorel

theorem columnSpan_eq_range (n m : ℕ) (A : RealMatrix n m) :
    columnSpan n m A = imageSubspace n m A := by
  unfold columnSpan imageSubspace
  rw [LinearMap.range_eq_map, ← (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.span_eq,
    Submodule.map_span, ← Set.range_comp]
  congr 2
  funext j
  change (WithLp.toLp 2 fun i : Fin n => A i j) =
    Matrix.toEuclideanLin A ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis j)
  change _ = Matrix.toLpLin 2 2 A (EuclideanSpace.basisFun (Fin m) ℝ j)
  rw [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  have hsingle : WithLp.ofLp (EuclideanSpace.single j (1 : ℝ)) = Pi.single j 1 := by
    funext i
    rfl
  rw [hsingle, Matrix.mulVec_single_one]
  rfl

theorem contract : Statement.{u} := by
  intro n m hmn Ω _ P _ G hG hMap
  obtain ⟨hMeas, hLaw, hRank, hEmpty, hFull, hrot⟩ :=
    GaussianSpanMatrixRange.contract.{u} n m hmn Ω P G hG
      ⟨hG.aemeasurable, hMap⟩
  have hRank' : ∀ᵐ ω ∂P, Module.finrank ℝ (columnSpan n m (G ω)) = m :=
    hRank.mono fun ω h => (congrArg (fun E : Subspace n => Module.finrank ℝ E)
      (columnSpan_eq_range n m (G ω))).trans h
  simp only [columnSpan_eq_range]
  refine ⟨hMeas, hLaw.map_eq, hRank', hEmpty, hFull, ?_⟩
  intro U
  obtain ⟨hEq, hMeasRot, hRotLaw, hAmbientRotLaw⟩ := hrot U
  exact ⟨hEq, hMeasRot, hRotLaw.map_eq, hAmbientRotLaw.map_eq⟩

end NumStability.HDP.Contract.GaussianSpanColumnGenerators
