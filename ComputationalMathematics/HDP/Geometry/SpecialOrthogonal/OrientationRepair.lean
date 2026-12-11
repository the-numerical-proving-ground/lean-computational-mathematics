import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarProbability
import ComputationalMathematics.Analysis.TestMatrices.Orthogonal.OrthogonalHaar
import Mathlib.Tactic

/-!
# Measurable orientation repair and special-orthogonal Haar law

A fixed coordinate reflection repairs the determinant of an orthogonal matrix
by right multiplication. The repair is measurable and equivariant under left
special-orthogonal multiplication. Its full pushforward sends the existing
orthogonal Haar probability to the actual special-orthogonal Haar probability.
Positive ambient dimension supplies the reflected coordinate. No Gaussian or
singular-value-decomposition sampling recipe enters these results.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory NumStability
open NumStability.HDP.Geometry.SpecialOrthogonal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

/-- The Borel σ-algebra of the Frobenius metric on the special orthogonal group. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusBorel n
local instance soBorel (n : ℕ) : BorelSpace (Frobenius.SpecialOrthogonal n) :=
  ⟨Frobenius.frobeniusBorel_eq n⟩

/-- Actual determinant-one inclusion; no extra action data are stored. -/
def toO (n : ℕ) : Frobenius.SpecialOrthogonal n →* RealOrthogonalGroup n where
  toFun A := ⟨A.val, (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Flip exactly one coordinate. Positivity is used only to obtain that coordinate. -/
def reflectionMatrix (n : ℕ) (hn : 0 < n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i = (⟨0, hn⟩ : Fin n) then -1 else 1)

lemma reflectionMatrix_orthogonal (n : ℕ) (hn : 0 < n) :
    reflectionMatrix n hn ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
  simp only [reflectionMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hi : i = (⟨0, hn⟩ : Fin n) <;> simp [Matrix.diagonal, Matrix.one_apply, hi]

/-- The reflection changing the sign of the first coordinate, as an orthogonal matrix. -/
def reflection (n : ℕ) (hn : 0 < n) : RealOrthogonalGroup n :=
  ⟨reflectionMatrix n hn, reflectionMatrix_orthogonal n hn⟩

lemma reflection_det (n : ℕ) (hn : 0 < n) :
    (reflection n hn : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  simp [reflection, reflectionMatrix, Matrix.det_diagonal]

lemma reflection_inv (n : ℕ) (hn : 0 < n) : (reflection n hn)⁻¹ = reflection n hn := by
  apply Subtype.ext
  change star (reflectionMatrix n hn) = reflectionMatrix n hn
  simp [reflectionMatrix, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

lemma orthogonal_det_cases (n : ℕ) (U : RealOrthogonalGroup n) :
    (U : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨
      (U : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.property)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hp : ((U : Matrix (Fin n) (Fin n) ℝ).det - 1) *
      ((U : Matrix (Fin n) (Fin n) ℝ).det + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hp | hp
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Correct the determinant by the SAME reference-stabilizing reflection used
in the deterministic core. This is a measurable map, not a homomorphism. -/
def orientationRepair (n : ℕ) (hn : 0 < n) (U : RealOrthogonalGroup n) :
    Frobenius.SpecialOrthogonal n :=
  if h : (U : Matrix (Fin n) (Fin n) ℝ).det = 1 then
    ⟨U.val, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨U.property, h⟩⟩
  else
    ⟨(U * reflection n hn).val, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(U * reflection n hn).property, by
        change ((U : Matrix (Fin n) (Fin n) ℝ) *
          (reflection n hn : Matrix (Fin n) (Fin n) ℝ)).det = 1
        rw [Matrix.det_mul, (orthogonal_det_cases n U).resolve_left h, reflection_det]
        norm_num⟩⟩

lemma orientationRepair_val (n : ℕ) (hn : 0 < n) (U : RealOrthogonalGroup n) :
    (orientationRepair n hn U).val =
      if (U : Matrix (Fin n) (Fin n) ℝ).det = 1 then U.val
      else (U * reflection n hn).val := by
  unfold orientationRepair
  split_ifs <;> rfl

lemma orientationRepair_measurable (n : ℕ) (hn : 0 < n) :
    Measurable (orientationRepair n hn) := by
  have hm : Measurable (fun U : RealOrthogonalGroup n => (orientationRepair n hn U).val) := by
    simp_rw [orientationRepair_val]
    apply Measurable.ite
    · exact (isClosed_eq continuous_subtype_val.matrix_det continuous_const).measurableSet
    · exact measurable_subtype_coe
    · change Measurable (fun U : RealOrthogonalGroup n =>
        (U : Matrix (Fin n) (Fin n) ℝ) * (reflection n hn : Matrix (Fin n) (Fin n) ℝ))
      exact measurable_subtype_coe.mul_const _
  have hrange : Set.range (Subtype.val : Frobenius.SpecialOrthogonal n →
      Matrix (Fin n) (Fin n) ℝ) = (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set _) := by
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      exact A.property
    · intro hM
      exact ⟨⟨M, hM⟩, rfl⟩
  have hEmb : MeasurableEmbedding (Subtype.val : Frobenius.SpecialOrthogonal n →
      Matrix (Fin n) (Fin n) ℝ) :=
    Topology.IsEmbedding.subtypeVal.measurableEmbedding
      (by rw [hrange]; exact (Frobenius.specialOrthogonal_isClosed n).measurableSet)
  exact hEmb.measurable_comp_iff.mp hm

lemma orientationRepair_equivariant (n : ℕ) (hn : 0 < n)
    (A : Frobenius.SpecialOrthogonal n) (U : RealOrthogonalGroup n) :
    orientationRepair n hn (toO n A * U) = A * orientationRepair n hn U := by
  have hdA : (A.val).det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2
  have hd : ((toO n A * U : RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ).det =
      (U : Matrix (Fin n) (Fin n) ℝ).det := by
    change (A.val * (U : Matrix (Fin n) (Fin n) ℝ)).det = _
    rw [Matrix.det_mul, hdA, one_mul]
  apply Subtype.ext
  by_cases h : (U : Matrix (Fin n) (Fin n) ℝ).det = 1 <;>
    simp [orientationRepair, hdA, h, toO, Matrix.det_mul, mul_assoc]

/-- Full O-Haar pushed by orientation repair is exactly actual SO-Haar,
proved from SO-equivariance and the existing compact Haar uniqueness theorem. -/
theorem orientationRepair_haar (n : ℕ) (hn : 0 < n) :
    (normalizedOrthogonalHaar n).map (orientationRepair n hn) = Frobenius.probabilityHaar n := by
  let ν := (normalizedOrthogonalHaar n).map (orientationRepair n hn)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    (orientationRepair_measurable n hn).aemeasurable
  have hleft (A : Frobenius.SpecialOrthogonal n) : ν.map (fun B => A * B) = ν := by
    have hcomp : (fun B : Frobenius.SpecialOrthogonal n => A * B) ∘ orientationRepair n hn =
        orientationRepair n hn ∘ (fun U : RealOrthogonalGroup n => toO n A * U) := by
      funext U
      exact (orientationRepair_equivariant n hn A U).symm
    change ((normalizedOrthogonalHaar n).map _).map _ = _
    rw [Measure.map_map (measurable_const_mul A) (orientationRepair_measurable n hn),
      hcomp, ← Measure.map_map (orientationRepair_measurable n hn)
        (measurable_const_mul (toO n A)), map_mul_left_eq_self]
  have : ν.IsMulLeftInvariant := ⟨hleft⟩
  have : IsProbabilityMeasure (Frobenius.probabilityHaar n) :=
    Frobenius.probabilityHaar_isProbability n
  have : (Frobenius.probabilityHaar n).IsMulLeftInvariant :=
    Frobenius.probabilityHaar_leftInvariant n
  apply (Frobenius.existsUnique_invariant_probability n).unique
  · refine ⟨inferInstance, ?_⟩
    intro S _ A
    rw [Set.image_mul_left]
    exact measure_preimage_mul ν A⁻¹ S
  · refine ⟨inferInstance, ?_⟩
    intro S _ A
    rw [Set.image_mul_left]
    exact measure_preimage_mul (Frobenius.probabilityHaar n) A⁻¹ S

end NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
end
