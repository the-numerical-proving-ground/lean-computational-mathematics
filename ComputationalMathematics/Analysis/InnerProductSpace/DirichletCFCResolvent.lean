import ComputationalMathematics.Analysis.InnerProductSpace.DirichletResolventMultiplier
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeat

/-!
# The genuine complex CFC rational resolvent

The actual rational multiplier defines a bounded self-adjoint contraction
of every positive complex Hilbert contraction. Its literal denominator
identity proves the actual affine equation, for every positive step h.
No variational/CFC identification, Euler limit or Markov law is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace NumStability.Analysis.InnerProductSpace.DirichletCFCResolvent

open DirichletResolventMultiplier DirichletCFCHeat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- The actual CFC value of the literal positive-step rational multiplier. -/
def step (R : H →L[ℂ] H) (h : ℝ) : H →L[ℂ] H := cfc (resolventMultiplier h) R

private theorem multiplier_continuousOn_spectrum (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) {h : ℝ} (hh : 0 < h) :
    ContinuousOn (resolventMultiplier h) (spectrum ℝ R) :=
  (continuousOn_resolventMultiplier hh).mono (spectrum_subset_unitInterval R hR hRn)

/-- The actual positive-step value is the genuine homomorphism value, with no fallback. -/
theorem step_eq_cfcHom (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {h : ℝ} (hh : 0 < h) :
    step R h = cfcHom (R := ℝ) hR.isSelfAdjoint
      ⟨fun r : spectrum ℝ R => resolventMultiplier h r,
        (multiplier_continuousOn_spectrum R hR hRn hh).domRestrict⟩ :=
  cfc_apply (resolventMultiplier h) R hR.isSelfAdjoint
    (multiplier_continuousOn_spectrum R hR hRn hh)

omit [Nontrivial H] in
/-- Real functional calculus produces an actual self-adjoint operator. -/
theorem step_isSelfAdjoint (R : H →L[ℂ] H) (h : ℝ) : IsSelfAdjoint (step R h) :=
  IsSelfAdjoint.cfc

/-- The true unit spectral interval bound proves original operator-norm contraction. -/
theorem norm_step_le_one (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {h : ℝ} (hh : 0 < h) : ‖step R h‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro r hr
  have hq := resolventMultiplier_mem_Icc hh (spectrum_subset_unitInterval R hR hRn hr)
  rw [Real.norm_of_nonneg hq.1]
  exact hq.2

/-- Literal scalar cancellation proves the genuine affine operator equation. -/
theorem step_affine_identity (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {h : ℝ} (hh : 0 < h) : h • step R h + (1 - h) • (R * step R h) = R := by
  have hq := multiplier_continuousOn_spectrum R hR hRn hh
  have hid : ContinuousOn (fun r : ℝ => r) (spectrum ℝ R) := continuous_id.continuousOn
  have he : cfc (fun r : ℝ => h * resolventMultiplier h r +
      (1 - h) * (r * resolventMultiplier h r)) R =
      h • step R h + (1 - h) • (R * step R h) := by
    rw [cfc_add R (fun r : ℝ => h * resolventMultiplier h r)
      (fun r : ℝ => (1 - h) * (r * resolventMultiplier h r))
      ((continuousOn_const (c := h)).mul hq)
      ((continuousOn_const (c := 1 - h)).mul (hid.mul hq)),
      cfc_const_mul h (resolventMultiplier h) R hq,
      cfc_const_mul (1 - h) (fun r : ℝ => r * resolventMultiplier h r) R (hid.mul hq),
      cfc_mul (fun r : ℝ => r) (resolventMultiplier h) R hid hq, cfc_id' ℝ R hR.isSelfAdjoint]
    rfl
  rw [← he]
  calc
    _ = cfc (fun r : ℝ => r) R := by
      apply cfc_congr
      intro r hr
      have hc := resolventMultiplier_mul_denominator hh
        (spectrum_subset_unitInterval R hR hRn hr)
      nlinarith only [hc]
    _ = R := cfc_id' ℝ R hR.isSelfAdjoint

end NumStability.Analysis.InnerProductSpace.DirichletCFCResolvent
