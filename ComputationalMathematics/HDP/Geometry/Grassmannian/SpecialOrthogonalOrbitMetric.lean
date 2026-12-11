import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalOrbit
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMetric
import ComputationalMathematics.HDP.Geometry.Grassmannian.BasisDefs
import ComputationalMathematics.Analysis.MatrixAlgebra
import Mathlib.Tactic

/-!
# Frobenius control of the actual Grassmannian orbit metric

Forward rotation conjugates the literal Euclidean orthogonal projector.
Projection contraction and orthogonal isometry give a bound by twice the
unnormalized Frobenius chord distance. The resulting orbit map is 2-Lipschitz
for the named projection metric and Frobenius metric, in every allowed rank.

The matrix operator norm and Frobenius norm are joined explicitly. No quotient
chord metric, concentration estimate, or invariant-law hypothesis is substituted
for the actual projector observation. Two narrow Mathlib calibrations avoid
importing the basis Johnson-Lindenstrauss correspondence facade.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open NumStability NumStability.RealProjection NumStability.EuclideanProjection
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
namespace NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit


/-- Existing actual ambient orthogonal operator, only a local abbreviation. -/
abbrev orthogonalOp (n : ℕ) (U : RealOrthogonalGroup n) :=
  NumStability.HDP.BasisGrassmannian.orthogonalOperator n U

lemma orthogonalOp_norm_map (n : ℕ) (U : RealOrthogonalGroup n) (x : Euclidean n) :
    ‖orthogonalOp n U x‖ = ‖x‖ := by
  exact (orthogonalGroupEuclideanLinearIsometryEquiv n U).norm_map x

lemma frobenius_sub_eq_distance (n : ℕ) (A B : Frobenius.SpecialOrthogonal n) :
    NumStability.frobNorm (fun i j => A.val i j - B.val i j) =
      Frobenius.frobeniusDistance n A B := by
  rw [NumStability.frobNorm_eq_sqrt_frobNormSq, Frobenius.frobeniusDistance_eq]
  congr 1
  simp only [NumStability.frobNormSq, Fintype.sum_prod_type]

lemma inverse_frobeniusDistance (n : ℕ) (A B : Frobenius.SpecialOrthogonal n) :
    Frobenius.frobeniusDistance n A⁻¹ B⁻¹ = Frobenius.frobeniusDistance n A B := by
  rw [Frobenius.frobeniusDistance_eq, Frobenius.frobeniusDistance_eq,
    Frobenius.inverse_val, Frobenius.inverse_val]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun _ => rfl)

/-- Exact L2 operator difference bounded by the unnormalized Frobenius chord
norm. The matrix Frobenius and L2 norms are named explicitly. -/
lemma orthogonalOp_sub_le_frobenius (n : ℕ) (A B : Frobenius.SpecialOrthogonal n) :
    ‖orthogonalOp n (toO n A) - orthogonalOp n (toO n B)‖ ≤
      Frobenius.frobeniusDistance n A B := by
  have hop : orthogonalOp n (toO n A) - orthogonalOp n (toO n B) =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (A.val - B.val) := by
    apply ContinuousLinearMap.ext
    intro x
    change Matrix.toEuclideanLin A.val x - Matrix.toEuclideanLin B.val x =
      Matrix.toEuclideanLin (A.val - B.val) x
    rw [map_sub]
    rfl
  rw [hop]
  have h := NumStability.opNorm2_le_frobNorm (fun i j => A.val i j - B.val i j)
  rw [frobenius_sub_eq_distance] at h
  exact h

/-- Narrow Mathlib isometry-inverse calibration. This avoids importing the
basis/JL facade solely for its two generic projection-action thin joins. -/
lemma orthogonal_isometry_symm_apply (n : ℕ) (U : RealOrthogonalGroup n)
    (x : Euclidean n) :
    (orthogonalGroupEuclideanLinearIsometryEquiv n U).symm x =
      orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹ x := by
  apply (orthogonalGroupEuclideanLinearIsometryEquiv n U).injective
  rw [(orthogonalGroupEuclideanLinearIsometryEquiv n U).apply_symm_apply]
  change x = Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)
    (Matrix.toEuclideanLin ((U⁻¹ : RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ) x)
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hU : (U : Matrix (Fin n) (Fin n) ℝ) *
      ((U⁻¹ : RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    change (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1
    exact U.property.2
  rw [hU, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Actual projector covariance is the ordinary Mathlib starProjection map
identity, not a supplied projector law. -/
lemma projection_rotate_eq_conjugate (n : ℕ) (U : RealOrthogonalGroup n) (E : Subspace n) :
    projectionOperator n (rotateSubspace n U E) =
      NumStability.HDP.BasisGrassmannian.conjugateProjector n U (projectionOperator n E) := by
  apply ContinuousLinearMap.ext
  intro x
  change (E.map (orthogonalGroupEuclideanLinearIsometryEquiv n U).toLinearEquiv.toLinearMap).starProjection x =
    orthogonalGroupEuclideanLinearIsometryEquiv n U
      (E.starProjection (orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹ x))
  rw [Submodule.starProjection_map_apply, orthogonal_isometry_symm_apply]

set_option maxHeartbeats 1600000 in
/-- Every fixed actual subspace has a 2-Lipschitz SO orbit for the
unnormalized Frobenius chord distance and actual projection distance.
This is deterministic, even in dimension0, with no concentration hypothesis. -/
theorem rotate_projectionDistance_le_two_frobenius (n : ℕ)
    (A B : Frobenius.SpecialOrthogonal n) (E : Subspace n) :
    projectionDistance n (rotateSubspace n (toO n A) E)
      (rotateSubspace n (toO n B) E) ≤ 2 * Frobenius.frobeniusDistance n A B := by
  rw [projectionDistance,
    projection_rotate_eq_conjugate,
    projection_rotate_eq_conjugate]
  have hδ : 0 ≤ Frobenius.frobeniusDistance n A B := by
    rw [Frobenius.frobeniusDistance_eq]
    exact Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hδ)
  intro x
  let P := projectionOperator n E
  let U := orthogonalOp n (toO n A)
  let V := orthogonalOp n (toO n B)
  let Ui := orthogonalOp n (toO n A⁻¹)
  let Vi := orthogonalOp n (toO n B⁻¹)
  have hP (y : Euclidean n) : ‖P y‖ ≤ ‖y‖ := E.norm_starProjection_apply_le y
  have hUi (y : Euclidean n) : ‖Ui y‖ = ‖y‖ := orthogonalOp_norm_map n _ y
  have hV (y : Euclidean n) : ‖V y‖ = ‖y‖ := orthogonalOp_norm_map n _ y
  have hdecomp : U (P (Ui x)) - V (P (Vi x)) =
      (U - V) (P (Ui x)) + V (P ((Ui - Vi) x)) := by
    simp only [sub_apply, map_sub]
    abel
  have hfirst : ‖(U - V) (P (Ui x))‖ ≤ ‖U - V‖ * ‖x‖ := by
    calc
      _ ≤ ‖U - V‖ * ‖P (Ui x)‖ := (U - V).le_opNorm _
      _ ≤ ‖U - V‖ * ‖Ui x‖ := mul_le_mul_of_nonneg_left (hP _) (norm_nonneg _)
      _ = _ := by rw [hUi]
  have hsecond : ‖V (P ((Ui - Vi) x))‖ ≤ ‖Ui - Vi‖ * ‖x‖ := by
    rw [hV]
    exact (hP _).trans ((Ui - Vi).le_opNorm x)
  have hUV : ‖U - V‖ ≤ Frobenius.frobeniusDistance n A B :=
    orthogonalOp_sub_le_frobenius n A B
  have hUiVi : ‖Ui - Vi‖ ≤ Frobenius.frobeniusDistance n A B := by
    simpa only [inverse_frobeniusDistance] using orthogonalOp_sub_le_frobenius n A⁻¹ B⁻¹
  change ‖U (P (Ui x)) - V (P (Vi x))‖ ≤ _
  rw [hdecomp]
  calc
    _ ≤ ‖(U - V) (P (Ui x))‖ + ‖V (P ((Ui - Vi) x))‖ := norm_add_le _ _
    _ ≤ ‖U - V‖ * ‖x‖ + ‖Ui - Vi‖ * ‖x‖ := add_le_add hfirst hsecond
    _ ≤ Frobenius.frobeniusDistance n A B * ‖x‖ +
        Frobenius.frobeniusDistance n A B * ‖x‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hUV (norm_nonneg x))
        (mul_le_mul_of_nonneg_right hUiVi (norm_nonneg x))
    _ = _ := by ring

/-- Literal projection metric and Frobenius metric, with all reference ranks
retained. No quotient chord metric replaces the projection distance. -/
theorem orbit_lipschitzWith_two (n m : ℕ) (hmn : m ≤ n) :
    letI : MetricSpace (Frobenius.SpecialOrthogonal n) := Frobenius.frobeniusMetric n
    letI : MetricSpace (Grassmannian n m) := ProjectionMetric.grassmannMetric n m
    LipschitzWith 2 (fun A => act n m A (reference n m hmn)) := by
  let : MetricSpace (Frobenius.SpecialOrthogonal n) := Frobenius.frobeniusMetric n
  let : MetricSpace (Grassmannian n m) := ProjectionMetric.grassmannMetric n m
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [ProjectionMetric.grassmannMetric_dist]
  change projectionDistance n (rotateSubspace n (toO n A) (reference n m hmn).val)
    (rotateSubspace n (toO n B) (reference n m hmn).val) ≤
      (2 : ℝ) * Frobenius.frobeniusDistance n A B
  exact rotate_projectionDistance_le_two_frobenius n A B _

end NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
end
