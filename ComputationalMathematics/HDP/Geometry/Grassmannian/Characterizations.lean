import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability
import ComputationalMathematics.Analysis.FiniteDimensional.Basis
import ComputationalMathematics.Analysis.OperatorNorms.ContinuousLinearMapMetric

/-!
# Coordinate, metric and law characterizations of the Grassmannian

The orthogonal action is literal matrix multiplication in Euclidean coordinates.
The selected endomorphism-ring metric is the projection operator distance, and
finite rank is characterized by a finite basis. Full intrinsic Haar laws are
characterized by invariance of every ambient Borel event under orthogonal maps,
for arbitrary measurable realizations and all ranks including both endpoints.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.RealSubspace

/-- The full intrinsic law is exactly invariance of every ambient Borel event. -/
theorem hasLaw_intrinsic_iff_all_borel_rotations {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (n m : ℕ) (hmn : m ≤ n) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Grassmannian n m)
    (hX : @Measurable Ω (Grassmannian n m) mΩ (grassmannBorel n m) X) :
    @HasLaw Ω (Grassmannian n m) mΩ (grassmannBorel n m)
      X (CanonicalLaw.intrinsicLaw n m hmn) P ↔
      ∀ (U : Matrix.orthogonalGroup (Fin n) ℝ) (A : Set (Subspace n)),
        @MeasurableSet (Subspace n) (subspaceBorel n) A →
        P {ω | (X ω).val ∈ A} =
          P {ω | (X ω).val.map (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)) ∈ A} := by
  let : MeasurableSpace (Subspace n) := subspaceBorel n
  let : MeasurableSpace (Grassmannian n m) := grassmannBorel n m
  constructor
  · intro hLaw
    have hVal : HasLaw (Subtype.val : Grassmannian n m → Subspace n)
        (CanonicalLaw.ambientLaw n m hmn) (CanonicalLaw.intrinsicLaw n m hmn) :=
      ⟨(CanonicalLaw.measurableEmbedding_val n m).measurable.aemeasurable,
        CanonicalLaw.intrinsic_map_val n m hmn⟩
    exact ((CanonicalLaw.uniform_iff_hasLaw n m hmn P X).mpr
      ⟨hX, hLaw, hVal.comp hLaw⟩).2
  · intro hInv
    exact ((CanonicalLaw.uniform_iff_hasLaw n m hmn P X).mp ⟨hX, hInv⟩).2.1

/-- The actual matrix-to-Euclidean linear map acts by the coordinate matrix sum. -/
theorem matrix_toEuclideanLin_apply_coordinate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Euclidean n) (i : Fin n) :
    Matrix.toEuclideanLin A x i = ∑ j, A i j * x j := by
  rfl

/-- The actual Euclidean subspace rank is equivalent to a basis of that size. -/
theorem subspace_finrank_eq_iff_nonempty_fin_basis (n m : ℕ) (E : Subspace n) :
    Module.finrank ℝ E = m ↔ Nonempty (Module.Basis (Fin m) ℝ E) :=
  NumStability.finiteDimensional_finrank_eq_iff_nonempty_basis m

/-- The selected endomorphism-ring metric is the operator norm of the projection difference. -/
theorem selected_endomorphismMetric_dist_eq_projection_opNorm
    (n : ℕ) (E F : Subspace n) :
    @dist (Euclidean n →L[ℝ] Euclidean n)
        (@PseudoMetricSpace.toDist _ (@MetricSpace.toPseudoMetricSpace _
          (@NormedRing.toMetricSpace _
            (ContinuousLinearMap.toNormedRing (𝕜 := ℝ) (E := Euclidean n)))))
        (projectionOperator n E) (projectionOperator n F) =
      ContinuousLinearMap.opNorm (projectionOperator n E - projectionOperator n F) := by
  exact NumStability.continuousLinearMap_endomorphismRing_dist_eq_opNorm_sub
    (projectionOperator n E) (projectionOperator n F)

end NumStability.HDP.RealSubspace

