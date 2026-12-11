import ComputationalMathematics.HDP.Matrix.GaussianLaw
import ComputationalMathematics.HDP.Geometry.Grassmannian.MatrixImageMeasurable
import ComputationalMathematics.Analysis.TestMatrices.Orthogonal.OrthogonalHaar
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# Gaussian Gram–Schmidt sampling of orthogonal Haar probability

The actual normalized Gram–Schmidt columns of a square real matrix define its
orthogonal factor on the full-column-rank set. Every dependent input uses the
identity matrix. The resulting total map is Borel and takes values in O(n) for
every matrix, with no rank or orthogonality assumption from a caller.

The existing iid Gaussian matrix law has independent Euclidean columns almost
surely. Gram–Schmidt covariance under actual linear isometries and full Gaussian
left-O invariance identify the entire pushforward as normalized orthogonal Haar
probability. Arbitrary realizations with that full Gaussian law are included,
and all natural dimensions are retained.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace NumStability.HDP.Matrix.GaussianQR
open NumStability

/-- The actual real Euclidean column space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Square real matrices with their literal finite coordinates. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
/-- The product σ-algebra on real square matrices, viewed as functions of their entries. -/
local instance matrixMeasurableSpace (n : ℕ) : MeasurableSpace (Mat n) := MeasurableSpace.pi

/-- Gram–Schmidt commutes with every actual linear isometry equivalence.
The statement includes dependent input families and zero residuals. -/
lemma gramSchmidt_map_isometry {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (f : Fin n → V) (i : Fin n) :
    InnerProductSpace.gramSchmidt ℝ (fun j => e (f j)) i =
      e (InnerProductSpace.gramSchmidt ℝ f i) := by
  classical
  apply wellFounded_lt.induction i
  intro i ih
  rw [InnerProductSpace.gramSchmidt_def ℝ (fun j => e (f j)) i,
    InnerProductSpace.gramSchmidt_def ℝ f i]
  simp only [map_sub, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ih j (Finset.mem_Iio.mp hj)]
  simp only [Submodule.starProjection_singleton, e.inner_map_map,
    e.norm_map, map_smul]

/-- Normalization is also equivariant, including its genuine zero value. -/
lemma gramSchmidtNormed_map_isometry {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (f : Fin n → V) (i : Fin n) :
    InnerProductSpace.gramSchmidtNormed ℝ (fun j => e (f j)) i =
      e (InnerProductSpace.gramSchmidtNormed ℝ f i) := by
  simp only [InnerProductSpace.gramSchmidtNormed, gramSchmidt_map_isometry,
    e.norm_map, map_smul]

/-- The existing measurable total recursion remains measurable after normalization. -/
lemma measurable_gramSchmidtNormed (n m : ℕ) (i : Fin m) :
    Measurable (fun f : Fin m → E n => InnerProductSpace.gramSchmidtNormed ℝ f i) := by
  have h := NumStability.HDP.RealSubspace.MatrixImage.measurable_gramSchmidt n m i
  simpa only [InnerProductSpace.gramSchmidtNormed] using! h.norm.fun_inv.fun_smul h

/-- IndependentColumns inputs have actual linearly independent Euclidean columns. -/
def IndependentColumns {n : ℕ} (A : Mat n) : Prop := LinearIndependent ℝ (NumStability.HDP.RealSubspace.MatrixImage.columns n n A)

/-- The full-column-rank branch is a genuine Borel set. -/
lemma measurableSet_independentColumns (n : ℕ) : MeasurableSet {A : Mat n | IndependentColumns A} :=
  isOpen_setOfPred_linearIndependent.measurableSet.preimage (NumStability.HDP.RealSubspace.MatrixImage.measurable_columns n n)

/-- The actual normalized Gram–Schmidt columns, without a rank precondition. -/
def rawQ {n : ℕ} (A : Mat n) : Mat n :=
  fun i j => InnerProductSpace.gramSchmidtNormed ℝ (NumStability.HDP.RealSubspace.MatrixImage.columns n n A) j i

/-- The total normalized Gram–Schmidt matrix is Borel, including zero residuals. -/
lemma measurable_rawQ (n : ℕ) : Measurable (rawQ : Mat n → Mat n) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply i).comp
    ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp
      ((measurable_gramSchmidtNormed n n j).comp (NumStability.HDP.RealSubspace.MatrixImage.measurable_columns n n)))

/-- Independent input columns give an actual orthogonal normalized Gram–Schmidt matrix. -/
lemma rawQ_mem_orthogonal {n : ℕ} {A : Mat n} (hA : IndependentColumns A) :
    rawQ A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hON := InnerProductSpace.gramSchmidtNormed_orthonormal hA
  apply (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
  ext i j
  simpa [rawQ, Matrix.mul_apply, Matrix.transpose_apply,
    PiLp.inner_apply, RCLike.inner_apply', mul_comm, Matrix.one_apply] using
    (orthonormal_iff_ite.mp hON i j)

/-- Rank-defective inputs use an actual identity fallback. -/
private def qMatrix {n : ℕ} (A : Mat n) : Mat n := by
  classical
  exact if IndependentColumns A then rawQ A else 1

private lemma qMatrix_mem_orthogonal {n : ℕ} (A : Mat n) :
    qMatrix A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  classical
  by_cases hA : IndependentColumns A
  · simpa only [qMatrix, ite_eq_left hA] using rawQ_mem_orthogonal hA
  · simp only [qMatrix, ite_eq_right hA]
    exact one_mem _

/-- An orthogonal output for every matrix, with no hypothesis supplied by a caller. -/
def Q {n : ℕ} (A : Mat n) : RealOrthogonalGroup n :=
  ⟨qMatrix A, qMatrix_mem_orthogonal A⟩

/-- On independent columns, Q is exactly the normalized Gram–Schmidt matrix. -/
lemma Q_coe_of_independentColumns {n : ℕ} {A : Mat n} (hA : IndependentColumns A) :
    (Q A : Mat n) = rawQ A := by
  classical
  simp only [Q, qMatrix, ite_eq_left hA]

/-- Every dependent-column input uses the actual identity orthogonal matrix. -/
lemma Q_of_dependentColumns {n : ℕ} {A : Mat n} (hA : ¬IndependentColumns A) : Q A = 1 := by
  classical
  apply Subtype.ext
  simp only [Q, qMatrix, ite_eq_right hA]
  rfl

/-- The complete orthogonal-valued factor, including its identity fallback, is Borel. -/
lemma measurable_Q (n : ℕ) : Measurable (Q : Mat n → RealOrthogonalGroup n) := by
  classical
  have hm : Measurable (qMatrix : Mat n → Mat n) :=
    by
      simpa only [qMatrix] using!
        Measurable.ite (measurableSet_independentColumns n) (measurable_rawQ n) measurable_const
  exact hm.subtype_mk

/-- The genuine matrix Gaussian law places probability one on the good branch. -/
lemma ae_independentColumns (n : ℕ) : ∀ᵐ A ∂NumStability.HDP.Matrix.Gaussian.law n n, IndependentColumns A := by
  have hrows := NumStability.HDP.Matrix.Gaussian.ae_linearIndependent_vectors n n le_rfl
  rw [← NumStability.HDP.Matrix.Gaussian.map_transpose n n] at hrows
  have hcols := (ae_map_iff (NumStability.HDP.Matrix.Gaussian.measurable_transpose n n).aemeasurable
    isOpen_setOfPred_linearIndependent.measurableSet).mp hrows
  filter_upwards [hcols] with A hA
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  change LinearIndependent ℝ (e.toLinearMap ∘ A.transpose)
  exact hA.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

/-- Literal Euclidean columns transform under the already existing orthogonal action. -/
private lemma columns_left {n : ℕ} (U : RealOrthogonalGroup n) (A : Mat n) :
    NumStability.HDP.RealSubspace.MatrixImage.columns n n ((U : Mat n) * A) =
      fun j => orthogonalGroupEuclideanLinearIsometryEquiv n U (NumStability.HDP.RealSubspace.MatrixImage.columns n n A j) := by
  funext j
  ext i
  change ((U : Mat n) * A) i j =
    (Matrix.mulVec (U : Mat n) (fun k => A k j)) i
  rfl

private lemma independentColumns_left {n : ℕ} (U : RealOrthogonalGroup n) {A : Mat n} (hA : IndependentColumns A) :
    IndependentColumns ((U : Mat n) * A) := by
  let e := orthogonalGroupEuclideanLinearIsometryEquiv n U
  unfold IndependentColumns
  rw [columns_left]
  exact hA.map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

/-- The total normalized Gram–Schmidt matrix commutes with fixed orthogonal left multiplication. -/
lemma rawQ_left {n : ℕ} (U : RealOrthogonalGroup n) (A : Mat n) :
    rawQ ((U : Mat n) * A) = (U : Mat n) * rawQ A := by
  ext i j
  have he := gramSchmidtNormed_map_isometry
    (orthogonalGroupEuclideanLinearIsometryEquiv n U) (NumStability.HDP.RealSubspace.MatrixImage.columns n n A) j
  rw [← columns_left U A] at he
  have h := congrArg (fun x : E n => x i) he
  change InnerProductSpace.gramSchmidtNormed ℝ
      (NumStability.HDP.RealSubspace.MatrixImage.columns n n ((U : Mat n) * A)) j i =
    ∑ k : Fin n, (U : Mat n) i k *
      InnerProductSpace.gramSchmidtNormed ℝ
        (NumStability.HDP.RealSubspace.MatrixImage.columns n n A) j k at h
  exact h

/-- Equivariance is restricted to the genuine full-rank branch; it is not
asserted for the identity fallback on deficient-rank matrices. -/
lemma Q_left_of_independentColumns {n : ℕ} (U : RealOrthogonalGroup n) {A : Mat n} (hA : IndependentColumns A) :
    Q ((U : Mat n) * A) = U * Q A := by
  apply Subtype.ext
  change (Q ((U : Mat n) * A) : Mat n) = (U : Mat n) * (Q A : Mat n)
  rw [Q_coe_of_independentColumns (independentColumns_left U hA), Q_coe_of_independentColumns hA, rawQ_left]

/-- Fixed orthogonal left covariance holds on an actual Gaussian probability-one set. -/
lemma ae_Q_left (n : ℕ) (U : RealOrthogonalGroup n) :
    (fun A : Mat n => Q ((U : Mat n) * A)) =ᵐ[NumStability.HDP.Matrix.Gaussian.law n n]
      (fun A => U * Q A) := by
  filter_upwards [ae_independentColumns n] with A hA
  exact Q_left_of_independentColumns U hA

/-- Complete pushforward invariance is derived from the actual Gaussian law
and the almost-everywhere covariance of the constructed map. -/
private lemma map_Q_left_invariant (n : ℕ) (U : RealOrthogonalGroup n) :
    ((NumStability.HDP.Matrix.Gaussian.law n n).map Q).map (fun V : RealOrthogonalGroup n => U * V) =
      (NumStability.HDP.Matrix.Gaussian.law n n).map Q := by
  have hL : Measurable (fun A : Mat n => (U : Mat n) * A) := by fun_prop
  have hM : Measurable (fun V : RealOrthogonalGroup n => U * V) := by fun_prop
  calc
    _ = (NumStability.HDP.Matrix.Gaussian.law n n).map (fun A : Mat n => U * Q A) :=
      Measure.map_map hM (measurable_Q n)
    _ = (NumStability.HDP.Matrix.Gaussian.law n n).map (fun A : Mat n => Q ((U : Mat n) * A)) :=
      Measure.map_congr (ae_Q_left n U).symm
    _ = ((NumStability.HDP.Matrix.Gaussian.law n n).map (fun A : Mat n => (U : Mat n) * A)).map Q :=
      (Measure.map_map (measurable_Q n) hL).symm
    _ = (NumStability.HDP.Matrix.Gaussian.law n n).map Q := by rw [NumStability.HDP.Matrix.Gaussian.map_left_orthogonal]

/-- The entire actual Gaussian Gram–Schmidt pushforward equals canonical O(n)
Haar probability, without any desired-law premise. -/
theorem map_Q_eq_normalizedOrthogonalHaar (n : ℕ) :
    (NumStability.HDP.Matrix.Gaussian.law n n).map Q = normalizedOrthogonalHaar n := by
  let ν : Measure (RealOrthogonalGroup n) := (NumStability.HDP.Matrix.Gaussian.law n n).map Q
  let : IsProbabilityMeasure ν :=
    inferInstance
  let : ν.IsMulLeftInvariant :=
    { map_mul_left_eq_self := fun U => map_Q_left_invariant n U }
  let : ν.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν (normalizedOrthogonalHaar n)

/-- Every actual Gaussian matrix realization has the same full orthogonal law
after the constructed Borel map, not merely matching column marginals. -/
theorem hasLaw_Q {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Ω → Mat n} (hA : HasLaw A (NumStability.HDP.Matrix.Gaussian.law n n) P) :
    HasLaw (fun ω => Q (A ω)) (normalizedOrthogonalHaar n) P := by
  have hQ : HasLaw (Q : Mat n → RealOrthogonalGroup n)
      (normalizedOrthogonalHaar n) (NumStability.HDP.Matrix.Gaussian.law n n) :=
    ⟨(measurable_Q n).aemeasurable, map_Q_eq_normalizedOrthogonalHaar n⟩
  exact hQ.fun_comp hA

end NumStability.HDP.Matrix.GaussianQR
