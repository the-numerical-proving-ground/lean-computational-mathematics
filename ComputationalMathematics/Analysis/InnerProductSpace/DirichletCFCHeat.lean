import ComputationalMathematics.Analysis.InnerProductSpace.DirichletHeatMultiplier
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Actual complex Hilbert heat operators from a positive contraction

Real continuous functional calculus on the existing complex Hilbert operator algebra applies
the literal resolvent multiplier. Actual positivity supplies self-adjointness,
and actual multiplier continuity identifies the value with the genuine cfcHom.
Scalar identities prove the semigroup law and uniform contraction. The weighted
scalar difference estimate gives Lipschitz time orbits on the actual resolvent
range; genuine dense range and uniform contraction then give joint and strong
continuity on the full Hilbert space. No real CFC, heat or continuity profile is
assumed. The eventual concrete L2 producer must supply the ordinary positive
contraction, dense range and nontriviality premises.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped NNReal

namespace NumStability.Analysis.InnerProductSpace.DirichletCFCHeat

open DirichletHeatMultiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- The actual continuous functional calculus of the literal real multiplier. -/
def heat (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := cfc (multiplier t) R

omit [Nontrivial H] in
/-- Actual positivity and continuity exclude the totalized fallback branch. -/
theorem heat_eq_cfcHom (R : H →L[ℂ] H) (hR : R.IsPositive) (t : ℝ) :
    heat R t = cfcHom (R := ℝ) hR.isSelfAdjoint
      ⟨fun r : spectrum ℝ R => multiplier t r, (multiplier_continuous t).continuousOn.domRestrict⟩ :=
  cfc_apply (multiplier t) R hR.isSelfAdjoint (multiplier_continuous t).continuousOn

/-- The real spectrum of the actual positive contraction lies in the resolvent interval. -/
theorem spectrum_subset_unitInterval (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) : spectrum ℝ R ⊆ Icc (0 : ℝ) 1 := by
  intro r hr
  refine ⟨spectrum_nonneg_of_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hR) hr, ?_⟩
  exact (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans hRn)

omit [Nontrivial H] in
/-- Time zero is the actual identity operator. -/
theorem heat_zero (R : H →L[ℂ] H) (hR : R.IsPositive) : heat R 0 = 1 := by
  have hf : multiplier 0 = fun _ : ℝ => (1 : ℝ) := funext multiplier_zero_time
  change cfc (multiplier 0) R = 1
  rw [hf]
  exact cfc_const_one ℝ R hR.isSelfAdjoint

omit [Nontrivial H] in
/-- The actual operators obey the genuine nonnegative-time semigroup law. -/
theorem heat_add (R : H →L[ℂ] H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heat R (s + t) = heat R s * heat R t := by
  have hf : multiplier (s + t) = fun r => multiplier s r * multiplier t r :=
    funext fun r => multiplier_add hs ht
  change cfc (multiplier (s + t)) R = cfc (multiplier s) R * cfc (multiplier t) R
  rw [hf]
  exact cfc_mul (multiplier s) (multiplier t) R
    (multiplier_continuous s).continuousOn (multiplier_continuous t).continuousOn

omit [Nontrivial H] in
/-- Real functional calculus gives actual Hermitian operators. -/
theorem heat_isSelfAdjoint (R : H →L[ℂ] H) (t : ℝ) : IsSelfAdjoint (heat R t) :=
  IsSelfAdjoint.cfc

/-- The scalar unit-interval bound gives the genuine operator-norm contraction. -/
theorem norm_heat_le_one (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : ‖heat R t‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro r hr
  rw [Real.norm_of_nonneg (multiplier_nonneg t r)]
  exact multiplier_le_one ht (spectrum_subset_unitInterval R hR hRn hr)

private theorem weighted_difference_le_of_le {s t r : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hr : r ∈ Icc (0 : ℝ) 1) :
    r * |multiplier t r - multiplier s r| ≤ t - s := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have he : multiplier t r - multiplier s r =
      multiplier s r * (multiplier (t - s) r - 1) := by
    have h := multiplier_add (r := r) hs hts
    rw [show s + (t - s) = t by ring] at h
    rw [h]
    ring
  rw [he, abs_mul, abs_of_nonneg (multiplier_nonneg s r)]
  calc
    r * (multiplier s r * |multiplier (t - s) r - 1|) =
        multiplier s r * (r * |multiplier (t - s) r - 1|) := by ring
    _ ≤ 1 * (r * |multiplier (t - s) r - 1|) :=
      mul_le_mul_of_nonneg_right (multiplier_le_one hs hr)
        (mul_nonneg hr.1 (abs_nonneg _))
    _ ≤ t - s := by simpa only [one_mul] using weighted_error_le hts hr

private theorem weighted_difference_le {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    r * |multiplier t r - multiplier s r| ≤ |t - s| := by
  rcases le_total s t with hst | hts
  · exact (weighted_difference_le_of_le hs hst hr).trans (le_abs_self _)
  · calc
      r * |multiplier t r - multiplier s r| =
          r * |multiplier s r - multiplier t r| := by rw [abs_sub_comm]
      _ ≤ s - t := weighted_difference_le_of_le ht hts hr
      _ = |t - s| := by rw [abs_of_nonpos (sub_nonpos.mpr hts)]; ring

/-- The actual CFC weighted difference estimate, with no spectral-gap premise. -/
theorem norm_heat_sub_mul_le (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖(heat R t - heat R s) * R‖ ≤ |t - s| := by
  have hf : cfc (fun r => (multiplier t r - multiplier s r) * r) R =
      (heat R t - heat R s) * R := by
    rw [cfc_mul (fun r => multiplier t r - multiplier s r) (fun r : ℝ => r) R
      ((multiplier_continuous t).sub (multiplier_continuous s)).continuousOn
      continuous_id.continuousOn]
    rw [cfc_sub (multiplier t) (multiplier s) R
      (multiplier_continuous t).continuousOn (multiplier_continuous s).continuousOn,
      cfc_id' ℝ R hR.isSelfAdjoint]
    rfl
  rw [← hf]
  apply norm_cfc_le (abs_nonneg _)
  intro r hr
  have hri := spectrum_subset_unitInterval R hR hRn hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hri.1, mul_comm]
  exact weighted_difference_le hs ht hri

/-- The requested error estimate on the actual resolvent image. -/
theorem norm_heat_sub_one_mul_le (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : ‖(heat R t - 1) * R‖ ≤ t := by
  have h := norm_heat_sub_mul_le R hR hRn (s := 0) (t := t) le_rfl ht
  simpa only [heat_zero R hR, sub_zero, abs_of_nonneg ht] using h

/-- True range orbits are Lipschitz in nonnegative time in the existing Hilbert norm. -/
theorem heat_range_lipschitz (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    (v : H) : LipschitzWith ‖v‖₊ (fun t : ℝ≥0 => heat R t (R v)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm]
  change ‖heat R (s : ℝ) (R v) - heat R (t : ℝ) (R v)‖ ≤
    ‖v‖ * dist (s : ℝ) (t : ℝ)
  rw [Real.dist_eq]
  calc
    ‖heat R (s : ℝ) (R v) - heat R (t : ℝ) (R v)‖ =
        ‖((heat R (s : ℝ) - heat R (t : ℝ)) * R) v‖ := rfl
    _ ≤ ‖(heat R (s : ℝ) - heat R (t : ℝ)) * R‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    _ ≤ |(s : ℝ) - (t : ℝ)| * ‖v‖ :=
      mul_le_mul_of_nonneg_right (norm_heat_sub_mul_le R hR hRn t.property s.property)
        (norm_nonneg _)
    _ = ‖v‖ * |(s : ℝ) - (t : ℝ)| := mul_comm _ _

/-- Genuine dense resolvent range plus actual uniform contraction gives joint continuity. -/
theorem heat_jointContinuous (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    (hDense : DenseRange R) :
    Continuous (fun p : ℝ≥0 × H => heat R p.1 p.2) := by
  apply continuous_prod_of_dense_continuous_lipschitzWith'
    (fun p : ℝ≥0 × H => heat R p.1 p.2) 1 hDense
  · intro t
    change LipschitzWith 1 (heat R (t : ℝ))
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := heat R (t : ℝ)) (K := 1) (norm_heat_le_one R hR hRn t.property)
  · rintro u ⟨v, rfl⟩
    exact (heat_range_lipschitz R hR hRn v).continuous

/-- Every actual Hilbert vector has a norm-continuous nonnegative-time heat orbit. -/
theorem heat_stronglyContinuous (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    (hDense : DenseRange R) (v : H) : Continuous (fun t : ℝ≥0 => heat R t v) := by
  exact (heat_jointContinuous R hR hRn hDense).comp (f := fun t : ℝ≥0 => (t, v))
    (continuous_id.prodMk (continuous_const (y := v)))


end NumStability.Analysis.InnerProductSpace.DirichletCFCHeat
