import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-!
# Gram square-root determinant density under actual frame changes

This module proves determinant and square-root determinant
covariance under real matrix congruence. The square-root identity requires no
positivity premise on the original matrix: its first scalar factor is always
a square. Positive definite matrices have positive density, and actual
continuous matrix families have continuous density. For actual vectors and
their literal finite linear combinations, the actual inner-product Gram
matrix obeys the congruence and hence the density formula.

Every finite index type is allowed, including the empty type. No existing
norm, topology or inner-product structure is replaced. These are prerequisites
for actual chart density transitions, not a construction of global volume or
a proof of general Ricci/Bochner/concentration theorems.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace NumStability.Analysis.InnerProductSpace.GramDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual determinant transformation under a real matrix congruence. -/
theorem det_congruence (G J : Matrix ι ι ℝ) :
    (J.transpose * G * J).det = J.det ^ 2 * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The real square-root density transforms by the absolute determinant.
No symmetry, nonsingularity or positivity assumption on G or J is needed. -/
theorem sqrt_det_congruence (G J : Matrix ι ι ℝ) :
    Real.sqrt (J.transpose * G * J).det = |J.det| * Real.sqrt G.det := by
  rw [det_congruence, Real.sqrt_mul (sq_nonneg J.det), Real.sqrt_sq_eq_abs]

/-- Actual positive definiteness gives a strictly positive density, also on
the empty index type where the determinant is one. -/
theorem sqrt_det_pos_of_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    0 < Real.sqrt G.det :=
  Real.sqrt_pos.mpr hG.det_pos

/-- Continuous matrix data gives continuous square-root determinant density,
without a constant-rank or positive-definiteness hypothesis. -/
theorem continuous_sqrt_det {X : Type*} [TopologicalSpace X]
    {G : X → Matrix ι ι ℝ} (hG : Continuous G) :
    Continuous (fun x => Real.sqrt (G x).det) :=
  Real.continuous_sqrt.comp hG.matrix_det

section ActualFrames
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
/-- The literal finite linear combination of ACTUAL vectors has the actual
congruence Gram matrix. This is proved from the pinned actual Gram bilinear
identity, not assumed as a frame-change profile. -/
theorem gram_frame_change (v : ι → E) (J : Matrix ι ι ℝ) :
    Matrix.gram ℝ (fun j => ∑ i, J i j • v i) =
      J.transpose * Matrix.gram ℝ v * J := by
  ext i j
  rw [Matrix.mul_assoc]
  simpa only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial] using
      (Matrix.star_dotProduct_gram_mulVec v (fun k => J k i) (fun k => J k j)).symm

/-- The actual finite-frame Gram density transforms by the actual absolute
matrix determinant, without linear independence assumptions. -/
theorem sqrt_det_gram_frame_change (v : ι → E) (J : Matrix ι ι ℝ) :
    Real.sqrt (Matrix.gram ℝ (fun j => ∑ i, J i j • v i)).det =
      |J.det| * Real.sqrt (Matrix.gram ℝ v).det := by
  rw [gram_frame_change, sqrt_det_congruence]

/-- Actual linear independence makes the actual Gram density positive. -/
theorem sqrt_det_gram_pos {v : ι → E} (hv : LinearIndependent ℝ v) :
    0 < Real.sqrt (Matrix.gram ℝ v).det :=
  sqrt_det_pos_of_posDef (Matrix.posDef_gram_of_linearIndependent hv)

/-- A finite family of actual continuously varying vectors has continuous
actual Gram density, in the already supplied inner-product space. -/
theorem continuous_sqrt_det_gram {X : Type*} [TopologicalSpace X]
    {v : X → ι → E} (hv : ∀ i, Continuous (fun x => v x i)) :
    Continuous (fun x => Real.sqrt (Matrix.gram ℝ (v x)).det) := by
  apply continuous_sqrt_det
  exact continuous_pi fun i => continuous_pi fun j => (hv i).inner (hv j)

end ActualFrames
end NumStability.Analysis.InnerProductSpace.GramDensity
