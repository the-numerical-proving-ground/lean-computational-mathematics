import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SkewOrthonormalBasis
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusTangentProjection

/-!
# Frobenius algebra of skew matrix commutators and tangent projections

These are explicit matrix identities
for the existing skew submodule, Frobenius inner product, and canonical
projection onto the actual orthogonality derivative kernel. The normalized
energy sum uses the actual existing skew orthonormal basis. No connection,
curvature, alternative builtin bracket, or global instance is introduced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace NumStability.HDP.Geometry.SpecialOrthogonal.SkewFrobeniusConnectionAlgebra

open OrthogonalLinearization OrthogonalFixedSkew SymmetricConstraintCalculus

/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices `Mat n`. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
/-- The Frobenius inner product on skew-symmetric matrices `Skew n`. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  FrobeniusInnerProduct.skewInnerProductSpace n
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional

/-- The existing explicit matrix commutator changes sign under exchange. -/
theorem commutator_swap {n : ℕ} (X Y : Mat n) :
    SkewCommutatorEnergy.commutator X Y =
      -SkewCommutatorEnergy.commutator Y X := by
  unfold SkewCommutatorEnergy.commutator
  abel

/-- Explicit skew commutators have the actual skew transpose relation. -/
theorem commutator_transpose {n : ℕ} (K L : Skew n) :
    (SkewCommutatorEnergy.commutator K.val L.val).transpose =
      -SkewCommutatorEnergy.commutator K.val L.val := by
  simp only [SkewCommutatorEnergy.commutator, Matrix.transpose_sub, Matrix.transpose_mul,
    (mem_skew_iff K.val).mp K.property, (mem_skew_iff L.val).mp L.property, neg_mul_neg]
  abel

/-- The explicit matrix commutator lies in the original actual skew submodule. -/
theorem commutator_mem_skew {n : ℕ} (K L : Skew n) :
    SkewCommutatorEnergy.commutator K.val L.val ∈
      skewAdjointMatricesSubmodule (1 : Mat n) :=
  (mem_skew_iff _).mpr (commutator_transpose K L)

/-- Frobenius ad-invariance for three vectors of the actual skew submodule,
with the existing commutator and literal matrix inclusion values. -/
theorem frobenius_ad_invariant {n : ℕ} (K L M : Skew n) :
    inner ℝ (SkewCommutatorEnergy.commutator K.val L.val) M.val =
      inner ℝ K.val (SkewCommutatorEnergy.commutator L.val M.val) := by
  have hcycle : Matrix.trace (L.val * K.val * M.val) =
      Matrix.trace (K.val * (M.val * L.val)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm L.val (K.val * M.val), Matrix.mul_assoc]
  rw [FrobeniusInnerProduct.inner_matrix_eq_trace,
    FrobeniusInnerProduct.inner_matrix_eq_trace, commutator_transpose K L,
    (mem_skew_iff K.val).mp K.property]
  simp only [SkewCommutatorEnergy.commutator, neg_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub]
  rw [hcycle]
  simp only [Matrix.mul_assoc]

/-- The canonical projection of this literal product is its half-commutator.
The projector is the actual constraint derivative kernel's `starProjection`. -/
theorem kernel_starProjection_mul_skew {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (K L : Skew n) :
    (OrthogonalLocalFiber.derivative A).ker.starProjection (A * (K.val * L.val)) =
      A * ((1 / 2 : ℝ) • SkewCommutatorEnergy.commutator K.val L.val) := by
  have hleft : A.transpose * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA
  have hread : A.transpose * (A * (K.val * L.val)) = K.val * L.val := by
    rw [← Matrix.mul_assoc, hleft, one_mul]
  have hdual : (A * (K.val * L.val)).transpose * A = L.val * K.val := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      (mem_skew_iff K.val).mp K.property, (mem_skew_iff L.val).mp L.property,
      neg_mul_neg, Matrix.mul_assoc (L.val * K.val) A.transpose A, hleft, mul_one]
  rw [FrobeniusTangentProjection.kernel_starProjection_apply A hA,
    FrobeniusTangentProjection.projectionFormula, hread, hdual]
  rfl

/-- The algebraic quarter-bracket energy identity. This asserts an explicit
matrix equality, without identifying it with any geometric curvature. -/
theorem quarter_commutator_energy {n : ℕ} (K L : Skew n) :
    (-1 / 4 : ℝ) * inner ℝ
        (SkewCommutatorEnergy.commutator
          (SkewCommutatorEnergy.commutator K.val L.val) L.val) K.val =
      (1 / 4 : ℝ) * ‖SkewCommutatorEnergy.commutator K.val L.val‖ ^ 2 := by
  let C : Skew n := ⟨SkewCommutatorEnergy.commutator K.val L.val,
    commutator_mem_skew K L⟩
  have hinner := frobenius_ad_invariant C L K
  change inner ℝ
      (SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator K.val L.val) L.val) K.val =
    inner ℝ (SkewCommutatorEnergy.commutator K.val L.val)
      (SkewCommutatorEnergy.commutator L.val K.val) at hinner
  rw [commutator_swap L.val K.val, inner_neg_right, real_inner_self_eq_norm_sq] at hinner
  rw [hinner]
  ring

/-- Sum the algebraic quarter-bracket energy over the existing normalized
Frobenius orthonormal basis. The coefficient uses real subtraction n−2, and
the statement retains all natural dimensions including the empty cases. -/
theorem quarter_orthonormal_energy_sum {n : ℕ} (K : Skew n) :
    (∑ p : SkewOrthonormalBasis.UpperPair n,
      (-1 / 4 : ℝ) * inner ℝ
        (SkewCommutatorEnergy.commutator
          (SkewCommutatorEnergy.commutator K.val (SkewOrthonormalBasis.basis n p).val)
          (SkewOrthonormalBasis.basis n p).val) K.val) =
      (((n : ℝ) - 2) / 4) * ‖K‖ ^ 2 := by
  calc
    _ = ∑ p : SkewOrthonormalBasis.UpperPair n,
        (1 / 4 : ℝ) *
          ‖SkewCommutatorEnergy.commutator (SkewOrthonormalBasis.basis n p).val K.val‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [quarter_commutator_energy K (SkewOrthonormalBasis.basis n p),
        commutator_swap K.val (SkewOrthonormalBasis.basis n p).val, norm_neg]
    _ = (1 / 4 : ℝ) * (∑ p : SkewOrthonormalBasis.UpperPair n,
        ‖SkewCommutatorEnergy.commutator (SkewOrthonormalBasis.basis n p).val K.val‖ ^ 2) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [SkewOrthonormalBasis.orthonormal_commutator_energy_sum K]; ring

end NumStability.HDP.Geometry.SpecialOrthogonal.SkewFrobeniusConnectionAlgebra
