import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusMultiplication
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusGeometry
import Mathlib.Tactic

/-!
# Frobenius geometry of a positive approximation-kernel seed

The squared distance from the identity is the actual unnormalized Frobenius
matrix distance. On SO(n) it equals 2n minus twice the trace and lies in [0,4n].
The seed 1 minus this energy divided by 8(n+1) lies in [1/2,1], attaining one
exactly at the identity, including dimensions zero and one. Polynomial
membership and approximation properties are separate results.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGeometry
open OrthogonalLinearization Frobenius FrobeniusInnerProduct FrobeniusMultiplication
/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) := matrixInnerProductSpace n

/-- The squared Frobenius distance `‖A - 1‖ ^ 2` from `A` to the identity matrix. -/
def distanceEnergy {n : ℕ} (A : SpecialOrthogonal n) : ℝ := ‖A.val - (1 : Mat n)‖ ^ 2

theorem norm_one_sq (n : ℕ) : ‖(1 : Mat n)‖ ^ 2 = (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_matrix_eq_trace]
  simp

theorem norm_special_sq {n : ℕ} (A : SpecialOrthogonal n) : ‖A.val‖ ^ 2 = (n : ℝ) := by
  have h := norm_mul_left A.val (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
    (1 : Mat n)
  have hn : ‖A.val‖ = ‖(1 : Mat n)‖ := by simpa only [mul_one] using h
  rw [hn, norm_one_sq]

theorem distanceEnergy_eq_trace {n : ℕ} (A : SpecialOrthogonal n) :
    distanceEnergy A = 2 * (n : ℝ) - 2 * Matrix.trace A.val := by
  unfold distanceEnergy
  rw [norm_sub_sq_real, norm_special_sq, norm_one_sq, inner_matrix_eq_trace]
  simp only [mul_one, Matrix.trace_transpose]
  ring

theorem distanceEnergy_nonneg {n : ℕ} (A : SpecialOrthogonal n) : 0 ≤ distanceEnergy A :=
  sq_nonneg _

theorem distanceEnergy_le {n : ℕ} (A : SpecialOrthogonal n) : distanceEnergy A ≤ 4 * (n : ℝ) := by
  have htrace : -(n : ℝ) ≤ Matrix.trace A.val := by
    calc
      -(n : ℝ) = ∑ i : Fin n, (-1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n, A.val i i := Finset.sum_le_sum (fun i _ =>
        (specialOrthogonal_entry_bounds n A i i).1)
      _ = Matrix.trace A.val := rfl
  rw [distanceEnergy_eq_trace]
  linarith

theorem distanceEnergy_eq_zero_iff {n : ℕ} (A : SpecialOrthogonal n) :
    distanceEnergy A = 0 ↔ A = 1 := by
  unfold distanceEnergy
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val h

/-- The function `1 - ‖A - 1‖ ^ 2 / (8 (n + 1))` on the special orthogonal group. -/
def kernelSeed {n : ℕ} (A : SpecialOrthogonal n) : ℝ :=
  1 - distanceEnergy A / (8 * ((n : ℝ) + 1))

theorem kernelSeed_bounds {n : ℕ} (A : SpecialOrthogonal n) :
    (1 : ℝ) / 2 ≤ kernelSeed A ∧ kernelSeed A ≤ 1 := by
  have hp : 0 < 8 * ((n : ℝ) + 1) := by positivity
  have hq : distanceEnergy A / (8 * ((n : ℝ) + 1)) ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [distanceEnergy_le A]
  have hq0 := div_nonneg (distanceEnergy_nonneg A) hp.le
  unfold kernelSeed
  constructor <;> linarith

theorem kernelSeed_eq_one_iff {n : ℕ} (A : SpecialOrthogonal n) :
    kernelSeed A = 1 ↔ A = 1 := by
  have hp : 0 < 8 * ((n : ℝ) + 1) := by positivity
  unfold kernelSeed
  rw [sub_eq_self, div_eq_zero_iff]
  simp only [ne_of_gt hp, or_false]
  exact distanceEnergy_eq_zero_iff A

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGeometry
