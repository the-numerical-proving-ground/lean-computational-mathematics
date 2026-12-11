import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Inner products pulled back by injective continuous linear maps

The form uses the existing normed spaces. Its unit set is bounded when the
domain is finite dimensional and the map is injective. This supplies the
fiberwise ingredients for metrics induced by smooth immersions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace NumStability.Analysis.InnerProductSpace.Pullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The literal ambient inner product evaluated after the same linear map. -/
def innerForm (f : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp f f

@[simp] theorem innerForm_apply (f : E →L[ℝ] F) (v w : E) :
    innerForm f v w = inner ℝ (f v) (f w) := rfl

theorem innerForm_symm (f : E →L[ℝ] F) (v w : E) :
    innerForm f v w = innerForm f w v := real_inner_comm _ _

@[simp, nolint simpNF] theorem innerForm_self (f : E →L[ℝ] F) (v : E) :
    innerForm f v v = ‖f v‖ ^ 2 := real_inner_self_eq_norm_sq _

theorem innerForm_pos (f : E →L[ℝ] F) (hf : Function.Injective f)
    (v : E) (hv : v ≠ 0) : 0 < innerForm f v v := by
  apply real_inner_self_pos.mpr
  intro h
  apply hv
  apply hf
  simpa using h

theorem innerForm_unit_isVonNBounded [FiniteDimensional ℝ E]
    (f : E →L[ℝ] F) (hf : Function.Injective f) :
    Bornology.IsVonNBounded ℝ {v : E | innerForm f v v < 1} := by
  obtain ⟨K, _hK, hanti⟩ := f.toLinearMap.injective_iff_antilipschitz.mp hf
  apply NormedSpace.isVonNBounded_of_isBounded ℝ
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨(K : ℝ), fun v hv => ?_⟩
  have hnorm : ‖f v‖ < 1 := by
    have hsq : ‖f v‖ ^ 2 < 1 := by simpa using hv
    nlinarith [norm_nonneg (f v)]
  calc
    ‖v‖ ≤ K * ‖f v‖ := f.bound_of_antilipschitz hanti v
    _ ≤ K := by nlinarith [K.coe_nonneg]

private theorem contDiff_flip {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ContDiff ℝ ∞ (fun T : G →L[ℝ] H →L[ℝ] ℝ => T.flip) := by
  apply IsBoundedLinearMap.contDiff
  exact { map_add := ContinuousLinearMap.flip_add
          map_smul := ContinuousLinearMap.flip_smul
          bound := ⟨1, zero_lt_one, fun T => by
            rw [ContinuousLinearMap.opNorm_flip, one_mul]⟩ }

/-- Forming the pullback is a smooth quadratic operation on linear maps. -/
theorem contDiff_innerForm : ContDiff ℝ ∞ (innerForm (E := E) (F := F)) := by
  let B : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  change ContDiff ℝ ∞ (fun f : E →L[ℝ] F => ((B.comp f).flip.comp f).flip)
  have h₀ : ContDiff ℝ ∞ (fun f : E →L[ℝ] F => B.comp f) :=
    contDiff_const.clm_comp contDiff_id
  have h₁ : ContDiff ℝ ∞ (fun f : E →L[ℝ] F => (B.comp f).flip) :=
    contDiff_flip.comp h₀
  have h₂ : ContDiff ℝ ∞ (fun f : E →L[ℝ] F => (B.comp f).flip.comp f) :=
    h₁.clm_comp contDiff_id
  exact contDiff_flip.comp h₂

end NumStability.Analysis.InnerProductSpace.Pullback
