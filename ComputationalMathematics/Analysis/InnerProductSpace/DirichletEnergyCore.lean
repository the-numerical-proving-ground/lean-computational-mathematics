import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genuine coercive energy of a symmetric nonpositive domain operator

The energy pairing is the actual ambient scalar product minus the scalar
product with the operator. Symmetry and nonpositivity prove positive-definite
inner-product core data and domination of the ambient squared norm. The core
is explicit data only: no norm or inner-product instance on the original
space or its domain is changed. Its completion is a separate construction.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.Analysis.InnerProductSpace.DirichletEnergyCore
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (D : Submodule ℝ H) (T : D →ₗ[ℝ] H)

/-- The actual coercive energy pairing attached to the given operator. -/
def energyPairing (u v : D) : ℝ := inner ℝ (u : H) (v : H) - inner ℝ (u : H) (T v)

/-- Nonpositivity gives the precise coercivity of this genuine energy. -/
theorem inner_self_le_energyPairing
    (hN : ∀ u : D, inner ℝ (u : H) (T u) ≤ 0) (u : D) :
    inner ℝ (u : H) (u : H) ≤ energyPairing D T u u := by
  unfold energyPairing
  linarith [hN u]

/-- Genuine symmetry and nonpositivity construct positive-definite core
DATA. This does not install a new norm on the original domain. -/
@[instance_reducible] def energyCore
    (hT : ∀ u v : D, inner ℝ (T u) (v : H) = inner ℝ (u : H) (T v))
    (hN : ∀ u : D, inner ℝ (u : H) (T u) ≤ 0) : _root_.InnerProductSpace.Core ℝ D where
  inner := energyPairing D T
  conj_inner_symm u v := by
    change energyPairing D T v u = energyPairing D T u v
    unfold energyPairing
    exact congrArg₂ (fun a b : ℝ => a - b)
      (real_inner_comm (u : H) (v : H))
      ((real_inner_comm (T u) (v : H)).trans (hT u v))
  re_inner_nonneg u := by
    change 0 ≤ energyPairing D T u u
    exact (real_inner_self_nonneg (x := (u : H))).trans (inner_self_le_energyPairing D T hN u)
  add_left u v w := by
    change inner ℝ ((u : H) + (v : H)) (w : H) - inner ℝ ((u : H) + (v : H)) (T w) = _
    simp only [inner_add_left, energyPairing]
    ring
  smul_left u v c := by
    change inner ℝ (c • (u : H)) (v : H) - inner ℝ (c • (u : H)) (T v) =
      c * energyPairing D T u v
    simp only [real_inner_smul_left, energyPairing]
    ring
  definite u hu := by
    change energyPairing D T u u = 0 at hu
    have hle := inner_self_le_energyPairing D T hN u
    have hz : inner ℝ (u : H) (u : H) = 0 :=
      le_antisymm (hu ▸ hle) (real_inner_self_nonneg (x := (u : H)))
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp hz

end NumStability.Analysis.InnerProductSpace.DirichletEnergyCore
