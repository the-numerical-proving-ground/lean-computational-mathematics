import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalLieBracket
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivative
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SkewFrobeniusConnectionAlgebra

/-!
# The actual projected orthogonal connection on invariant fields

Differentiate the actual ambient inclusion images of Mathlib's builtin
invariant vector fields. The canonical orthogonal kernel projection then
identifies the actual projected derivative with one half of the builtin Lie
bracket field, for both existing O and SO carriers and their chosen atlases.
The actual differential at the identity is retained throughout. No curvature,
Ricci tensor, tangent norm or coordinate derivative is stipulated.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantConnection
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothInclusion OrthogonalSmoothGroup OrthogonalTranslationDerivative
  OrthogonalProjectedDerivative OrthogonalLieBracket

/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) := Matrix.finiteDimensional

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Skew n) M]

theorem actualDerivative_of_right_image
    (j : M → Mat n) (hj : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ j)
    (W : M → Skew n) (L : Mat n)
    (hL : ∀ A, ambientField j W A = j A * L) (A : M) (v : Skew n) :
    actualDerivative (ambientField j W) A v = actualDerivative j A v * L := by
  let R := (ContinuousLinearMap.mul ℝ (Mat n)).flip L
  have heq : ambientField j W = (R : Mat n → Mat n) ∘ j := funext hL
  have hd := (R.hasFDerivAt.hasMFDerivAt.comp A
    ((hj A).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt).mfderiv
  change (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (ambientField j W) A) v = _
  rw [heq, hd]
  rfl

theorem projectedDerivative_image_of_matrix_images
    (j : M → Mat n) (hj : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ j)
    (horth : ∀ A, j A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative j A))
    (V W : M → Skew n) (K L : Skew n)
    (hK : ∀ A, ambientField j V A = j A * K.val)
    (hL : ∀ A, ambientField j W A = j A * L.val) (A : M) :
    actualDerivative j A (projectedDerivative j hj horth hinj V W A) =
      j A * ((1 / 2 : ℝ) • SkewCommutatorEnergy.commutator K.val L.val) := by
  rw [projectedDerivative_image, actualDerivative_of_right_image j hj W L.val hL]
  change (OrthogonalLocalFiber.derivative (j A)).ker.starProjection
    (ambientField j V A * L.val) = _
  rw [hK, Matrix.mul_assoc]
  exact SkewFrobeniusConnectionAlgebra.kernel_starProjection_mul_skew (j A) (horth A) K L
end Generic

/-- The chosen charts of the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := orthogonalLieGroup n
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) := specialLieGroup n
local instance orthogonalMinGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) (minSmoothness ℝ 3) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  LieGroup.of_le (n := ∞)
    (by simp)
local instance specialMinGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) (minSmoothness ℝ 3) (Frobenius.SpecialOrthogonal n) :=
  LieGroup.of_le (n := ∞)
    (by simp)

theorem orthogonalProjectedDerivative_invariant {n : ℕ}
    (v w : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalProjectedDerivative (mulInvariantVectorField v) (mulInvariantVectorField w) A =
      (1 / 2 : ℝ) • mulInvariantVectorField (⁅v, w⁆ : GroupLieAlgebra
        (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) A := by
  let j : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n := Subtype.val
  let hj := contMDiff_orthogonal_val n
  let ho : ∀ B, j B ∈ Matrix.orthogonalGroup (Fin n) ℝ := (fun A => A.property)
  let K := leftReadout j hj ho (1 : Matrix.orthogonalGroup (Fin n) ℝ) v
  let L := leftReadout j hj ho (1 : Matrix.orthogonalGroup (Fin n) ℝ) w
  have hK : K.val = orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) v := by
    simp [K, leftReadout_val, j, orthogonalDerivative]
  have hL : L.val = orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) w := by
    simp [L, leftReadout_val, j, orthogonalDerivative]
  apply orthogonal_mfderiv_val_injective A
  change actualDerivative j A
    (projectedDerivative j hj ho orthogonal_mfderiv_val_injective
      (mulInvariantVectorField v) (mulInvariantVectorField w) A) = _
  rw [projectedDerivative_image_of_matrix_images j hj ho
    orthogonal_mfderiv_val_injective (mulInvariantVectorField v) (mulInvariantVectorField w) K L
    (fun B => by simpa only [ambientField, hK] using orthogonalDerivative_mulInvariantVectorField v B)
    (fun B => by simpa only [ambientField, hL] using orthogonalDerivative_mulInvariantVectorField w B)]
  rw [map_smul]
  change j A * ((1 / 2 : ℝ) • SkewCommutatorEnergy.commutator K.val L.val) =
    (1 / 2 : ℝ) • orthogonalDerivative A
      (mulInvariantVectorField (⁅v, w⁆ : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) A)
  rw [orthogonalDerivative_mulInvariantVectorField, orthogonalDerivative_bracket]
  simp only [hK, hL, SkewCommutatorEnergy.commutator, Matrix.mul_smul, j]

theorem specialProjectedDerivative_invariant {n : ℕ}
    (v w : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
    (A : Frobenius.SpecialOrthogonal n) :
    specialProjectedDerivative (mulInvariantVectorField v) (mulInvariantVectorField w) A =
      (1 / 2 : ℝ) • mulInvariantVectorField (⁅v, w⁆ : GroupLieAlgebra
        (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) A := by
  let j : (Frobenius.SpecialOrthogonal n) → Mat n := Subtype.val
  let hj := contMDiff_special_val n
  let ho : ∀ B, j B ∈ Matrix.orthogonalGroup (Fin n) ℝ := (fun A => (Frobenius.toO n A).property)
  let K := leftReadout j hj ho (1 : Frobenius.SpecialOrthogonal n) v
  let L := leftReadout j hj ho (1 : Frobenius.SpecialOrthogonal n) w
  have hK : K.val = specialDerivative (1 : Frobenius.SpecialOrthogonal n) v := by
    simp [K, leftReadout_val, j, specialDerivative]
  have hL : L.val = specialDerivative (1 : Frobenius.SpecialOrthogonal n) w := by
    simp [L, leftReadout_val, j, specialDerivative]
  apply special_mfderiv_val_injective A
  change actualDerivative j A
    (projectedDerivative j hj ho special_mfderiv_val_injective
      (mulInvariantVectorField v) (mulInvariantVectorField w) A) = _
  rw [projectedDerivative_image_of_matrix_images j hj ho
    special_mfderiv_val_injective (mulInvariantVectorField v) (mulInvariantVectorField w) K L
    (fun B => by simpa only [ambientField, hK] using specialDerivative_mulInvariantVectorField v B)
    (fun B => by simpa only [ambientField, hL] using specialDerivative_mulInvariantVectorField w B)]
  rw [map_smul]
  change j A * ((1 / 2 : ℝ) • SkewCommutatorEnergy.commutator K.val L.val) =
    (1 / 2 : ℝ) • specialDerivative A
      (mulInvariantVectorField (⁅v, w⁆ : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) A)
  rw [specialDerivative_mulInvariantVectorField, specialDerivative_bracket]
  simp only [hK, hL, SkewCommutatorEnergy.commutator, Matrix.mul_smul, j]

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantConnection
