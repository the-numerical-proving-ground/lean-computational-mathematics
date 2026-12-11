import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFixedSkew
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusDefs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Field

/-!
# One-parameter subgroups from actual skew matrix exponentials

The curve is the actual power-series matrix exponential exp(tK).
Orthogonality follows from transpose and commuting exponentials, and
continuity of the real determinant fixes its value at one. The resulting
special orthogonal curve is a continuous one-parameter subgroup in every
natural dimension, including zero. Its actual ambient derivative and both
translated derivatives are computed explicitly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Geometry.SpecialOrthogonal.SkewExponentialFlow
open OrthogonalLinearization OrthogonalFixedSkew
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The rational normed algebra structure on real `n × n` matrices, by restriction of scalars from
`ℝ`. -/
local instance matrixRatNormedAlgebra (n : ℕ) : NormedAlgebra ℚ (Mat n) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Mat n)

/-- The actual matrix power series evaluated on tK. -/
def flowMatrix {n : ℕ} (K : Skew n) (t : ℝ) : Mat n := NormedSpace.exp (t • K.val)

@[simp] theorem flowMatrix_zero {n : ℕ} (K : Skew n) : flowMatrix K 0 = 1 := by
  simp [flowMatrix, NormedSpace.exp_zero]

theorem flowMatrix_add {n : ℕ} (K : Skew n) (s t : ℝ) :
    flowMatrix K (s + t) = flowMatrix K s * flowMatrix K t := by
  unfold flowMatrix
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl K.val).smul_left s).smul_right t)

theorem flowMatrix_transpose {n : ℕ} (K : Skew n) (t : ℝ) :
    (flowMatrix K t).transpose = NormedSpace.exp (-(t • K.val)) := by
  rw [flowMatrix, ← Matrix.exp_transpose, Matrix.transpose_smul,
    (mem_skew_iff K.val).mp K.property, smul_neg]

theorem flowMatrix_orthogonal {n : ℕ} (K : Skew n) (t : ℝ) :
    flowMatrix K t ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
  rw [flowMatrix_transpose]
  unfold flowMatrix
  rw [← NormedSpace.exp_add_of_commute (Commute.refl (t • K.val)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

theorem flowMatrix_hasDerivAt {n : ℕ} (K : Skew n) (t : ℝ) :
    HasDerivAt (flowMatrix K) (flowMatrix K t * K.val) t := by
  exact hasDerivAt_exp_smul_const K.val t

theorem flowMatrix_continuous {n : ℕ} (K : Skew n) : Continuous (flowMatrix K) :=
  continuous_iff_continuousAt.mpr (fun t => (flowMatrix_hasDerivAt K t).continuousAt)

theorem flowMatrix_det_sq {n : ℕ} (K : Skew n) (t : ℝ) :
    (flowMatrix K t).det ^ 2 = 1 := by
  have h := congrArg Matrix.det
    ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (flowMatrix_orthogonal K t))
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two] using h

theorem flowMatrix_det {n : ℕ} (K : Skew n) (t : ℝ) : (flowMatrix K t).det = 1 := by
  have hs : Set.EqOn ((fun s : ℝ => (flowMatrix K s).det) ^ 2) 1 Set.univ := by
    intro s _
    exact flowMatrix_det_sq K s
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq
      (flowMatrix_continuous K).matrix_det.continuousOn hs with h | h
  · exact h (Set.mem_univ t)
  · have h0 := h (Set.mem_univ (0 : ℝ))
    simp only [flowMatrix_zero, Matrix.det_one, Pi.neg_apply, Pi.one_apply] at h0
    norm_num at h0

theorem flowMatrix_special {n : ℕ} (K : Skew n) (t : ℝ) :
    flowMatrix K t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨flowMatrix_orthogonal K t, flowMatrix_det K t⟩

/-- A genuine one-parameter curve in the determinant-one orthogonal group. -/
def specialFlow {n : ℕ} (K : Skew n) (t : ℝ) : Frobenius.SpecialOrthogonal n :=
  ⟨flowMatrix K t, flowMatrix_special K t⟩

@[simp] theorem specialFlow_val {n : ℕ} (K : Skew n) (t : ℝ) :
    (specialFlow K t).val = flowMatrix K t := rfl

@[simp] theorem specialFlow_zero {n : ℕ} (K : Skew n) : specialFlow K 0 = 1 := by
  apply Subtype.ext
  exact flowMatrix_zero K

theorem specialFlow_add {n : ℕ} (K : Skew n) (s t : ℝ) :
    specialFlow K (s + t) = specialFlow K s * specialFlow K t := by
  apply Subtype.ext
  exact flowMatrix_add K s t

theorem specialFlow_continuous {n : ℕ} (K : Skew n) : Continuous (specialFlow K) :=
  (flowMatrix_continuous K).subtype_mk _

theorem left_mul_flow_hasDerivAt {n : ℕ} (K : Skew n) (A : Mat n) (t : ℝ) :
    HasDerivAt (fun s => A * flowMatrix K s) (A * (flowMatrix K t * K.val)) t := by
  simpa only [zero_mul, zero_add] using!
    (hasDerivAt_const t A).mul (flowMatrix_hasDerivAt K t)

theorem flow_mul_right_hasDerivAt {n : ℕ} (K : Skew n) (A : Mat n) (t : ℝ) :
    HasDerivAt (fun s => flowMatrix K s * A) ((flowMatrix K t * K.val) * A) t := by
  simpa only [mul_zero, add_zero] using!
    (flowMatrix_hasDerivAt K t).mul (hasDerivAt_const t A)

end NumStability.HDP.Geometry.SpecialOrthogonal.SkewExponentialFlow
