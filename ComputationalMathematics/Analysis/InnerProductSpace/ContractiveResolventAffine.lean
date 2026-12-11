import ComputationalMathematics.Analysis.InnerProductSpace.ContractiveInclusionResolvent

/-!
# The actual affine equation for variational resolvents

For a contractive inclusion I between the original real Hilbert spaces,
the actual all-step Lax--Milgram resolvent solves
`(h Id + (1-h) I I*) R_h = I I*` for every h>0.
The same form construction applied to the actual adjoint proves injectivity
of the affine operator and hence uniqueness of its solution. No rational CFC
identity or Markov/convergence profile is supplied.
-/

noncomputable section
set_option autoImplicit false

namespace NumStability.Analysis.InnerProductSpace.ContractiveResolventAffine

open ContractiveInclusionResolvent

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K]

/-- Original-norm contractivity passes to the genuine Hilbert adjoint. -/
theorem adjoint_norm_le (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖) (v : K) :
    ‖I.adjoint v‖ ≤ ‖v‖ := by
  have hop : ‖I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u => by simpa only [one_mul] using hI u)
  have hadj : ‖I.adjoint‖ = ‖I‖ := ContinuousLinearMap.adjoint.norm_map I
  calc
    ‖I.adjoint v‖ ≤ ‖I.adjoint‖ * ‖v‖ := I.adjoint.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hadj.trans_le hop) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- The actual affine polynomial in the step-one operator I I*. -/
def affineOperator (I : H →L[ℝ] K) (h : ℝ) : K →L[ℝ] K :=
  h • ContinuousLinearMap.id ℝ K + (1 - h) • I.comp I.adjoint

/-- Adjoint duality identifies its literal pairing with the original step form. -/
theorem affineOperator_pairing (I : H →L[ℝ] K) (h : ℝ) (v w : K) :
    inner ℝ (affineOperator I h v) w = stepForm I.adjoint h v w := by
  change inner ℝ (h • v + (1 - h) • I (I.adjoint v)) w = _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ← ContinuousLinearMap.adjoint_inner_right, stepForm_apply]

/-- Positive-step coercivity proves injectivity, including all h>1. -/
theorem affineOperator_injective (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) : Function.Injective (affineOperator I h) := by
  intro v w hvw
  have hz : affineOperator I h (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  obtain ⟨c, hc, hcoercive⟩ := stepForm_coercive I.adjoint (adjoint_norm_le I hI) h hh
  have hb := hcoercive (v - w)
  rw [← affineOperator_pairing, hz, inner_zero_left] at hb
  by_contra hne
  have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact not_lt_of_ge hb (mul_pos (mul_pos hc hd) hd)

/-- The genuine variational identity yields the actual affine resolvent equation. -/
theorem stepResolvent_affine_identity (I : H →L[ℝ] K)
    (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖) (h : ℝ) (hh : 0 < h) (f : K) :
    affineOperator I h (stepResolvent I hI h hh f) = I (I.adjoint f) := by
  let u := energySolution I hI h hh f
  have hu : h • u + (1 - h) • I.adjoint (I u) = I.adjoint f := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact (stepForm_apply I h u w).symm.trans (energySolution_variational I hI h hh f w)
  have himage := congrArg I hu
  simpa only [map_add, map_smul] using! himage

/-- Every solution of the actual affine equation equals the variational resolvent. -/
theorem eq_stepResolvent_of_affine (I : H →L[ℝ] K)
    (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖) (h : ℝ) (hh : 0 < h) (f y : K)
    (hy : affineOperator I h y = I (I.adjoint f)) :
    y = stepResolvent I hI h hh f := by
  apply affineOperator_injective I hI h hh
  exact hy.trans (stepResolvent_affine_identity I hI h hh f).symm

end NumStability.Analysis.InnerProductSpace.ContractiveResolventAffine
