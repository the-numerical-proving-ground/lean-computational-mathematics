import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Tactic

/-!
# Literal positive matrix quadratic seminorms in the original coordinate space

A positive semidefinite real matrix defines a bundled
seminorm equal to its square-root quadratic expression. The existing Pi norm,
topology and scalar action remain the ambient structures: no instance is
installed. The triangle inequality is extracted from the actual positive form.
Degenerate matrices and empty finite coordinate types are included.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace NumStability.Analysis.Geometry.MatrixQuadraticSeminorm

variable {ι : Type*} [Fintype ι]

/-- The actual square-root positive quadratic form, bundled as an ordinary
seminorm without changing the original coordinate-space norm or topology. -/
def quadraticSeminorm (A : Matrix ι ι ℝ) (hA : A.PosSemidef) : Seminorm ℝ (ι → ℝ) where
  toFun v := Real.sqrt (v ⬝ᵥ (A *ᵥ v))
  map_zero' := by simp
  neg' v := by simp only [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  add_le' u v := by
    have h := @norm_add_le (ι → ℝ) (A.toSeminormedAddCommGroup hA).toSeminormedAddGroup u v
    change Real.sqrt ((A *ᵥ (u+v)) ⬝ᵥ (u+v)) ≤
      Real.sqrt ((A *ᵥ u) ⬝ᵥ u)+Real.sqrt ((A *ᵥ v) ⬝ᵥ v) at h
    simpa only [dotProduct_comm] using h
  smul' r v := by
    have he : (r • v) ⬝ᵥ (A *ᵥ (r • v)) = r^2*(v ⬝ᵥ (A *ᵥ v)) := by
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [he, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

/-- The bundled seminorm is exactly the original literal quadratic expression. -/
theorem quadraticSeminorm_apply (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (v : ι → ℝ) :
    quadraticSeminorm A hA v = Real.sqrt (v ⬝ᵥ (A *ᵥ v)) := rfl

/-- Its triangle inequality is available in the original Pi coordinate norm
without installing the norm associated to the matrix. -/
theorem sqrt_quadratic_add_le (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (u v : ι → ℝ) :
    Real.sqrt ((u+v) ⬝ᵥ (A *ᵥ (u+v))) ≤
      Real.sqrt (u ⬝ᵥ (A *ᵥ u))+Real.sqrt (v ⬝ᵥ (A *ᵥ v)) :=
  (quadraticSeminorm A hA).add_le' u v

end NumStability.Analysis.Geometry.MatrixQuadraticSeminorm
