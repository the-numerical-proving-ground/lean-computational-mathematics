import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialCoreHeat
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Continuous linear extension of the actual polynomial-core action

Density of the canonical polynomial core follows from the actual polynomial
algebra closure theorem. The canonical subtype inclusion is uniformly inducing
and preserves its inherited norm. The actual bounded core map extends into
complete C(SO,Real), with agreement on the core and uniqueness among continuous
linear maps satisfying that agreement. The extension has norm at most one and
inherits real linearity from its constructed continuous linear map.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatExtension
open Frobenius OrthogonalPolynomialDensity OrthogonalPolynomialCoreHeat

/-- Density of the exact core follows from the actual polynomial closure theorem. -/
theorem core_dense (n : ℕ) : Dense (Core n : Set C(SpecialOrthogonal n, ℝ)) := by
  change Dense (polynomialAlgebra n : Set C(SpecialOrthogonal n, ℝ))
  rw [dense_iff_closure_eq]
  exact congrArg
    (fun A : Subalgebra ℝ C(SpecialOrthogonal n, ℝ) => (A : Set C(SpecialOrthogonal n, ℝ)))
    (polynomialAlgebra_topologicalClosure n)

/-- The canonical inclusion for the actual inherited polynomial-core norm. -/
def coreInclusion (n : ℕ) : Core n →L[ℝ] C(SpecialOrthogonal n, ℝ) := (Core n).subtypeL

theorem coreInclusion_denseRange (n : ℕ) : DenseRange (coreInclusion n) := by
  change DenseRange (Subtype.val : Core n → C(SpecialOrthogonal n, ℝ))
  exact denseRange_subtype_val.mpr (core_dense n)

theorem coreInclusion_isUniformInducing (n : ℕ) : IsUniformInducing (coreInclusion n) := by
  change IsUniformInducing (Subtype.val : Core n → C(SpecialOrthogonal n, ℝ))
  exact isUniformEmbedding_subtype_val.isUniformInducing

theorem coreInclusion_norm (n : ℕ) (f : Core n) : ‖coreInclusion n f‖ = ‖f‖ := rfl

/-- The actual continuous linear extension along the canonical dense inclusion. -/
def continuousAction (n : ℕ) (t : ℝ≥0) :
    C(SpecialOrthogonal n, ℝ) →L[ℝ] C(SpecialOrthogonal n, ℝ) :=
  (coreActionToContinuous n t).extend (coreInclusion n)

/-- This extension agrees with the actual core action at every actual core element. -/
theorem continuousAction_apply_core (n : ℕ) (t : ℝ≥0) (f : Core n) :
    continuousAction n t f.val = rawFlow t f := by
  exact ContinuousLinearMap.extend_eq (coreActionToContinuous n t)
    (coreInclusion_denseRange n) (coreInclusion_isUniformInducing n) f

/-- Literal CLM agreement with the actual bounded core operator. -/
theorem continuousAction_comp_core (n : ℕ) (t : ℝ≥0) :
    (continuousAction n t).comp (coreInclusion n) = coreActionToContinuous n t := by
  apply ContinuousLinearMap.ext
  intro f
  exact continuousAction_apply_core n t f

/-- The actual extension has operator norm at most one in the actual continuous sup norm. -/
theorem norm_continuousAction_le_one (n : ℕ) (t : ℝ≥0) : ‖continuousAction n t‖ ≤ 1 := by
  have h : ‖continuousAction n t‖ ≤ ‖coreActionToContinuous n t‖ := by
    simpa only [continuousAction, NNReal.coe_one, one_mul] using
      (ContinuousLinearMap.opNorm_extend_le (coreActionToContinuous n t)
        (e := coreInclusion n) (N := (1 : ℝ≥0)) (coreInclusion_denseRange n)
        (fun f => by
          change ‖f‖ ≤ (1 : ℝ) * ‖f‖
          simpa only [one_mul] using (le_rfl : ‖f‖ ≤ ‖f‖)))
  exact h.trans (norm_coreActionToContinuous_le_one n t)

/-- Agreement on the actual core uniquely determines the actual continuous extension. -/
theorem continuousAction_unique (n : ℕ) (t : ℝ≥0)
    (G : C(SpecialOrthogonal n, ℝ) →L[ℝ] C(SpecialOrthogonal n, ℝ))
    (hG : ∀ f : Core n, G f.val = rawFlow t f) : continuousAction n t = G := by
  apply ContinuousLinearMap.extend_unique (coreActionToContinuous n t)
    (coreInclusion_denseRange n) (coreInclusion_isUniformInducing n) G
  apply ContinuousLinearMap.ext
  intro f
  exact hG f

/-- Real additivity is inherited from the actual constructed CLM. -/
theorem continuousAction_add (n : ℕ) (t : ℝ≥0) (f g : C(SpecialOrthogonal n, ℝ)) :
    continuousAction n t (f + g) = continuousAction n t f + continuousAction n t g :=
  (continuousAction n t).map_add f g

/-- Real scalar linearity is inherited from the actual constructed CLM. -/
theorem continuousAction_smul (n : ℕ) (t : ℝ≥0) (c : ℝ) (f : C(SpecialOrthogonal n, ℝ)) :
    continuousAction n t (c • f) = c • continuousAction n t f :=
  (continuousAction n t).map_smul c f

/-- The actual extension contracts every actual continuous-function norm. -/
theorem norm_continuousAction_apply_le (n : ℕ) (t : ℝ≥0) (f : C(SpecialOrthogonal n, ℝ)) :
    ‖continuousAction n t f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    (continuousAction n t).le_of_opNorm_le (norm_continuousAction_le_one n t) f

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatExtension
