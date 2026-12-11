import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic

/-!
# Borel measurability of actual matrix images

Every finite rectangular matrix has its actual Euclidean image as an ambient
real subspace. Its orthogonal projection is a finite sum of singleton
projections obtained from Mathlib's total Gram–Schmidt process. Zero residuals
contribute zero, so the formula and its Borel measurability hold at every rank.

The projection-matrix and operator-norm Borel structures agree by the existing
subspace API. Consequently every measurable matrix realization has a measurable
actual image on its entire sample space. Empty dimensions and singular matrices
are included.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace NumStability.HDP.RealSubspace.MatrixImage

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Real `n × m` matrices. -/
abbrev RealMatrix (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ
/-- The entrywise product σ-algebra on real `n × m` matrices. -/
local instance matrixMeasurableSpace (n m : ℕ) : MeasurableSpace (RealMatrix n m) :=
  MeasurableSpace.pi
/-- Subspaces of `ℝⁿ` carry the σ-algebra `subspaceBorel n`. -/
local instance ambientBorel (n : ℕ) : MeasurableSpace (RealSubspace.Subspace n) :=
  RealSubspace.subspaceBorel n

/-- The actual singleton projection, including its zero-vector value, is Borel. -/
lemma measurable_singleton_projection {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}
    {v x : Ω → E n} (hv : Measurable v) (hx : Measurable x) :
    Measurable (fun ω => (ℝ ∙ v ω).starProjection (x ω)) := by
  simp_rw [Submodule.starProjection_singleton]
  exact ((Continuous.measurable2 continuous_inner hv hx).div (hv.norm.pow_const 2)).smul hv

/-- The same singleton projector as a literal zero-retaining scaled rank-one operator. -/
lemma singleton_projection_eq_rankOne {n : ℕ} (v : E n) :
    (ℝ ∙ v).starProjection =
      (‖v‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ v v := by
  ext x
  simp [Submodule.starProjection_singleton, InnerProductSpace.rankOne_apply,
    smul_smul, div_eq_mul_inv, mul_comm]

/-- Every coordinate of the existing total Gram–Schmidt recursion is measurable. -/
lemma measurable_gramSchmidt (n m : ℕ) (i : Fin m) :
    Measurable (fun f : Fin m → E n => InnerProductSpace.gramSchmidt ℝ f i) := by
  classical
  apply wellFounded_lt.induction i
  intro i ih
  have heq : (fun f : Fin m → E n => InnerProductSpace.gramSchmidt ℝ f i) =
      (fun f => f i - ∑ j ∈ Finset.Iio i,
        (ℝ ∙ InnerProductSpace.gramSchmidt ℝ f j).starProjection (f i)) := by
    funext f
    exact InnerProductSpace.gramSchmidt_def ℝ f i
  rw [heq]
  apply (measurable_pi_apply i).sub
  apply Finset.measurable_sum
  intro j hj
  exact measurable_singleton_projection (ih j (Finset.mem_Iio.mp hj))
    (measurable_pi_apply i)
/-- Projection onto the span of a finite orthogonal family is the sum of the
actual singleton projections. Zero vectors require no exceptional branch. -/
lemma span_projection_apply_eq_sum_singleton (n m : ℕ) (v : Fin m → E n)
    (hv : Pairwise fun i j => inner ℝ (v i) (v j) = 0) (x : E n) :
    (Submodule.span ℝ (Set.range v)).starProjection x =
      ∑ i : Fin m, (ℝ ∙ v i).starProjection x := by
  classical
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · apply Submodule.sum_mem
    intro i _
    rw [Submodule.starProjection_singleton]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ i : Fin m, inner ℝ ((ℝ ∙ v i).starProjection x) (v j)) =
          inner ℝ ((ℝ ∙ v j).starProjection x) (v j) := by
        apply Finset.sum_eq_single j
        · intro i _ hij
          rw [Submodule.starProjection_singleton]
          simp [inner_smul_left, hv hij]
        · simp
      rw [hsum]
      simpa only [inner_sub_left] using
        (ℝ ∙ v j).starProjection_inner_eq_zero x (v j)
          (Submodule.mem_span_singleton_self (v j))
    | zero => simp
    | add y z hy hz hY hZ => simp only [inner_add_right, hY, hZ, add_zero]
    | smul c y hy hY => simp only [inner_smul_right, hY, mul_zero]

/-- Total Gram–Schmidt gives the actual span projector for every input family. -/
lemma gramSchmidt_projection_apply (n m : ℕ) (f : Fin m → E n) (x : E n) :
    (Submodule.span ℝ (Set.range f)).starProjection x =
      ∑ i : Fin m,
        (ℝ ∙ InnerProductSpace.gramSchmidt ℝ f i).starProjection x := by
  rw [← InnerProductSpace.span_gramSchmidt ℝ f]
  exact span_projection_apply_eq_sum_singleton n m
    (InnerProductSpace.gramSchmidt ℝ f)
    (InnerProductSpace.gramSchmidt_pairwise_orthogonal ℝ f) x

/-- Exact finite sum identity at the level of continuous linear operators. -/
lemma gramSchmidt_projection_operator (n m : ℕ) (f : Fin m → E n) :
    (Submodule.span ℝ (Set.range f)).starProjection =
      ∑ i : Fin m, (ℝ ∙ InnerProductSpace.gramSchmidt ℝ f i).starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [_root_.sum_apply] using gramSchmidt_projection_apply n m f x

/-- Applying the actual span projector to a fixed vector is Borel in every family. -/
lemma measurable_span_projection_apply (n m : ℕ) (x : E n) :
    Measurable (fun f : Fin m → E n =>
      (Submodule.span ℝ (Set.range f)).starProjection x) := by
  have heq : (fun f : Fin m → E n =>
      (Submodule.span ℝ (Set.range f)).starProjection x) =
      (fun f => ∑ i : Fin m,
        (ℝ ∙ InnerProductSpace.gramSchmidt ℝ f i).starProjection x) := by
    funext f
    exact gramSchmidt_projection_apply n m f x
  rw [heq]
  exact Finset.measurable_sum _ fun i _ =>
    measurable_singleton_projection (measurable_gramSchmidt n m i) measurable_const

/-- Literal Euclidean columns of a rectangular matrix. -/
def columns (n m : ℕ) (A : RealMatrix n m) : Fin m → E n :=
  fun j => WithLp.toLp 2 (fun i => A i j)

/-- Literal image for every outcome, including zero and deficient-rank matrices. -/
def image (n m : ℕ) (A : RealMatrix n m) : RealSubspace.Subspace n :=
  LinearMap.range (Matrix.toEuclideanLin A)

lemma measurable_columns (n m : ℕ) : Measurable (columns n m) := by
  exact Measurable.of_eval fun j =>
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
      (Measurable.of_eval fun i =>
        (measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Actual linear-map image equals the exact span of all actual Euclidean columns. -/
lemma image_eq_span_columns (n m : ℕ) (A : RealMatrix n m) :
    image n m A = Submodule.span ℝ (Set.range (columns n m A)) := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] E n := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let d : E m ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  have hlin : Matrix.toEuclideanLin A =
      e.toLinearMap.comp ((Matrix.toLin' A).comp d.toLinearMap) := rfl
  unfold image
  rw [hlin, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top (Matrix.toLin' A) d.range,
    Matrix.range_toLin', Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨z, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨A.col j, ⟨j, rfl⟩, rfl⟩

/-- Projection-matrix entry is the coordinate of the actual projector applied
to the corresponding standard basis vector. -/
lemma projectionMatrix_entry (n : ℕ) (S : RealSubspace.Subspace n) (i j : Fin n) :
    NumStability.RealProjection.subspaceProjectionMatrix n S i j =
      (S.starProjection (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i := by
  have h := congrArg (fun z : E n => z i)
    (NumStability.RealProjection.subspaceProjectionMatrix_action n S
      (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
  change (Matrix.mulVec (NumStability.RealProjection.subspaceProjectionMatrix n S)
    (Pi.single j (1 : ℝ))) i =
      (S.starProjection (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i at h
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h

/-- The complete actual projection matrix of an arbitrary matrix image is Borel. -/
lemma measurable_image_projectionMatrix (n m : ℕ) :
    Measurable (fun A : RealMatrix n m =>
      NumStability.RealProjection.subspaceProjectionMatrix n (image n m A)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have heq : (fun A : RealMatrix n m =>
      NumStability.RealProjection.subspaceProjectionMatrix n (image n m A) i j) =
      (fun A => ((Submodule.span ℝ (Set.range (columns n m A))).starProjection
        (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i) := by
    funext A
    rw [image_eq_span_columns, projectionMatrix_entry]
  rw [heq]
  exact (measurable_pi_apply i).comp
    ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp
      ((measurable_span_projection_apply n m
        (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).comp (measurable_columns n m)))

/-- Every actual image is projection-Borel measurable on the full matrix space.
There is no rank assumption and no exceptional-outcome modification. -/
theorem measurable_image (n m : ℕ) : Measurable (image n m) := by
  change @Measurable (RealMatrix n m) (RealSubspace.Subspace n)
    inferInstance (RealSubspace.subspaceBorel n) (image n m)
  rw [RealSubspace.subspaceBorel_eq_projectionMatrixComap,
    RealSubspace.projectionMatrixComap]
  exact measurable_comap_iff.mpr (measurable_image_projectionMatrix n m)

/-- Every measurable rectangular matrix realization has a measurable actual
image at every outcome, on an arbitrary measurable space. -/
theorem measurable_image_of_measurable {Ω : Type u} [MeasurableSpace Ω]
    (n m : ℕ) (G : Ω → RealMatrix n m) (hG : Measurable G) :
    Measurable (fun ω => image n m (G ω)) :=
  (measurable_image n m).comp hG

end NumStability.HDP.RealSubspace.MatrixImage
