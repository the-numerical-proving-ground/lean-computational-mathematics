import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHouseholderPair
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Actual orthogonal matrices and finite Householder factorizations

The pinned matrix/Euclidean linear-map algebra equivalence converts an actual
orthogonal matrix to an actual Euclidean linear isometry equivalence. Literal
coordinate calculation identifies the previously constructed unit-normal
Householder matrix with the pinned hyperplane reflection. Normalization gives
the reflection for every nonzero normal, with the zero normal contributing
the actual identity matrix. Cartan–Dieudonné then transfers to an actual finite
matrix factorization, in every natural dimension. Parity and global SO
path-connectedness are separate subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Submodule
open scoped Topology BigOperators InnerProductSpace Matrix
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHouseholderFactorization
open OrthogonalLinearization Frobenius OrthogonalHouseholderPair
/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra

/-- The actual matrix action preserves the genuine Euclidean inner product. -/
theorem orthogonal_toLpLin_inner {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Matrix.toLpLin 2 2 A.val x) (Matrix.toLpLin 2 2 A.val y) = inner ℝ x y := by
  have hA : A.val.transpose * A.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply', conj_trivial]
  change (A.val *ᵥ (fun i => x i)) ⬝ᵥ (A.val *ᵥ (fun i => y i)) =
    (fun i => x i) ⬝ᵥ (fun i => y i)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hA, Matrix.vecMul_one]

/-- The actual orthogonal matrix, acting as a genuine real Euclidean isometry. -/
def orthogonalEuclideanIsometry {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((Matrix.toLpLin 2 2 A.val).isometryOfInner (orthogonal_toLpLin_inner A)).toLinearIsometryEquiv rfl

theorem orthogonalEuclideanIsometry_toLinearMap {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthogonalEuclideanIsometry A).toLinearMap = Matrix.toLpLin 2 2 A.val := rfl

private def matrixActionEquiv (n : ℕ) : Mat n ≃ₐ[ℝ]
    Module.End ℝ (EuclideanSpace ℝ (Fin n)) := Matrix.toLpLinAlgEquiv 2

/-- Matrix coordinates of actual Euclidean isometries, preserving group products. -/
def isometryMatrix (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) →* Mat n where
  toFun φ := (matrixActionEquiv n).symm φ.toLinearMap
  map_one' := by
    have h : (1 : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap =
        (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) := by
      ext x
      rfl
    exact (congrArg (matrixActionEquiv n).symm h).trans (map_one (matrixActionEquiv n).symm)
  map_mul' φ ψ := by
    have h : (φ * ψ).toLinearMap = φ.toLinearMap * ψ.toLinearMap := by
      ext x
      rfl
    exact (congrArg (matrixActionEquiv n).symm h).trans
      (map_mul (matrixActionEquiv n).symm φ.toLinearMap ψ.toLinearMap)

theorem isometryMatrix_orthogonalEuclideanIsometry {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    isometryMatrix n (orthogonalEuclideanIsometry A) = A.val := by
  calc
    _ = (matrixActionEquiv n).symm (orthogonalEuclideanIsometry A).toLinearMap := rfl
    _ = (matrixActionEquiv n).symm (Matrix.toLpLin 2 2 A.val) :=
      congrArg (matrixActionEquiv n).symm (orthogonalEuclideanIsometry_toLinearMap A)
    _ = A.val := (matrixActionEquiv n).symm_apply_apply A.val

/-- Literal unit-normal Householder action equals the pinned actual hyperplane reflection. -/
theorem householderMatrix_toLpLin_reflection {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    Matrix.toLpLin 2 2 (householderMatrix u) = ((ℝ ∙ u)ᗮ.reflection).toLinearMap := by
  apply LinearMap.ext
  intro x
  have hreflection : ((ℝ ∙ u)ᗮ.reflection) x = x - (2 * inner ℝ u x) • u := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
    norm_num [smul_smul, smul_eq_mul, neg_sub]
    simp only [two_smul, two_mul, add_smul]
  change Matrix.toLpLin 2 2 (householderMatrix u) x = ((ℝ ∙ u)ᗮ.reflection) x
  rw [hreflection]
  apply PiLp.ext
  intro i
  change (∑ j : Fin n, householderMatrix u i j * x j) = x i - (2 * inner ℝ u x) * u i
  simp_rw [householderMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have hdelta : (∑ j : Fin n, (1 : Mat n) i j * x j) = x i :=
    congrFun (Matrix.one_mulVec (fun j : Fin n => x j)) i
  rw [hdelta]
  have hin : inner ℝ u x = ∑ j : Fin n, u j * x j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  rw [hin]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Normalize a genuine Euclidean normal without changing its real line. -/
def normalizedNormal {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (‖w‖⁻¹ : ℝ) • w

theorem normalizedNormal_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (hw : w ≠ 0) :
    ‖normalizedNormal w‖ = 1 := norm_smul_inv_norm hw

/-- The actual matrix of a hyperplane reflection, allowing zero as the identity. -/
def hyperplaneReflectionMatrix {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Mat n :=
  if w = 0 then 1 else householderMatrix (normalizedNormal w)

@[simp] theorem hyperplaneReflectionMatrix_zero (n : ℕ) :
    hyperplaneReflectionMatrix (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  simp [hyperplaneReflectionMatrix]

/-- The actual normalized matrix represents exactly the pinned hyperplane reflection. -/
theorem isometryMatrix_reflection {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    isometryMatrix n ((ℝ ∙ w)ᗮ.reflection) = hyperplaneReflectionMatrix w := by
  by_cases hw : w = 0
  · subst w
    have hz : ((ℝ ∙ (0 : EuclideanSpace ℝ (Fin n)))ᗮ.reflection) = 1 := by
      apply LinearIsometryEquiv.ext
      intro x
      apply Submodule.reflection_mem_subspace_eq_self
      simp
    rw [hz, map_one, hyperplaneReflectionMatrix_zero]
  · have hn := normalizedNormal_norm w hw
    have hspan : ℝ ∙ normalizedNormal w = ℝ ∙ w :=
      Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw))) w
    have hQ : Matrix.toLpLin 2 2 (hyperplaneReflectionMatrix w) =
        ((ℝ ∙ w)ᗮ.reflection).toLinearMap := by
      rw [hyperplaneReflectionMatrix, ite_eq_right hw]
      have h := householderMatrix_toLpLin_reflection (normalizedNormal w) hn
      have hr : ((ℝ ∙ normalizedNormal w)ᗮ.reflection) = ((ℝ ∙ w)ᗮ.reflection) :=
        congrArg (fun K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => Kᗮ.reflection) hspan
      exact h.trans (congrArg (fun r : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin n) => r.toLinearMap) hr)
    calc
      isometryMatrix n ((ℝ ∙ w)ᗮ.reflection) =
          (matrixActionEquiv n).symm ((ℝ ∙ w)ᗮ.reflection).toLinearMap := rfl
      _ = (matrixActionEquiv n).symm
          (Matrix.toLpLin 2 2 (hyperplaneReflectionMatrix w)) :=
        congrArg (matrixActionEquiv n).symm hQ.symm
      _ = hyperplaneReflectionMatrix w :=
        (matrixActionEquiv n).symm_apply_apply (hyperplaneReflectionMatrix w)

/-- Cartan–Dieudonné transferred to actual matrix coordinates and the original
orthogonal carrier. Zero normals retain their honest identity factors. -/
theorem exists_reflection_factorization {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ l : List (EuclideanSpace ℝ (Fin n)), l.length ≤ n ∧
      A.val = (l.map hyperplaneReflectionMatrix).prod := by
  obtain ⟨l, hlen, heq⟩ := (orthogonalEuclideanIsometry A).reflections_generate_dim
  refine ⟨l, ?_, ?_⟩
  · simpa only [finrank_euclideanSpace_fin] using hlen
  · have h := congrArg (isometryMatrix n) heq
    rw [isometryMatrix_orthogonalEuclideanIsometry, map_list_prod] at h
    simpa only [List.map_map, Function.comp_def, isometryMatrix_reflection] using h

/-- The same actual finite factorization applies to every existing SO point. -/
theorem special_exists_reflection_factorization {n : ℕ} (A : SpecialOrthogonal n) :
    ∃ l : List (EuclideanSpace ℝ (Fin n)), l.length ≤ n ∧
      A.val = (l.map hyperplaneReflectionMatrix).prod :=
  exists_reflection_factorization
    ⟨A.val, (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHouseholderFactorization
