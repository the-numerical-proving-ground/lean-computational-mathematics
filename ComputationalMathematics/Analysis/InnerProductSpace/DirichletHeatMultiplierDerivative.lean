import ComputationalMathematics.Analysis.InnerProductSpace.DirichletHeatMultiplier
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Actual positive-time multiplier derivatives and uniform weighted remainders

The literal multiplier has a genuine scalar
time derivative at positive time. Its nonpositive spectral branch is locally
zero, while its positive branch is the actual exponential formula. Multiplying
the derivative by r removes its singular coefficient: it is exactly
-(1-r) times the SAME multiplier, including at r=0. Actual joint continuity and
compactness give uniform continuity of this weighted derivative on [0,1]. A
genuine mean-value argument then proves a uniform first-order remainder bound.
No derivative, generator, uniform-convergence or PDE profile is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace NumStability.Analysis.InnerProductSpace.DirichletHeatMultiplierDerivative

open DirichletHeatMultiplier

/-- The actual time derivative, with the genuine zero value on the nonpositive branch. -/
def timeDerivative (t r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else (1 - r⁻¹) * multiplier t r

/-- The nonsingular weighted derivative used on the actual resolvent image. -/
def weightedDerivative (t r : ℝ) : ℝ := -(1 - r) * multiplier t r

/-- A genuine positive-time derivative of the literal multiplier at every real spectral value. -/
theorem hasDerivAt_multiplier {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun s : ℝ => multiplier s r) (timeDerivative t r) t := by
  by_cases hr : r ≤ 0
  · rw [timeDerivative, ite_eq_left hr]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact multiplier_of_nonpos hs hr
  · have hrp : 0 < r := lt_of_not_ge hr
    have hd : HasDerivAt (fun s : ℝ => Real.exp (s - s / r))
        ((1 - r⁻¹) * multiplier t r) t := by
      apply (((hasDerivAt_id t).sub ((hasDerivAt_id t).div_const r)).exp).congr_deriv
      change Real.exp (t - t / r) * (1 - 1 / r) =
        (1 - r⁻¹) * multiplier t r
      rw [multiplier_of_pos ht hrp]
      simp only [one_div]
      ring
    rw [timeDerivative, ite_eq_right hr]
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact multiplier_of_pos hs hrp

/-- The literal weighted time-derivative identity includes the actual spectral zero. -/
theorem weighted_timeDerivative {t r : ℝ} (ht : 0 < t)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    r * timeDerivative t r = weightedDerivative t r := by
  by_cases hr0 : r = 0
  · subst r
    rw [timeDerivative, ite_eq_left le_rfl, weightedDerivative,
      multiplier_of_nonpos ht le_rfl]
    ring
  · have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    rw [timeDerivative, ite_eq_right (not_le.mpr hrp), weightedDerivative]
    field_simp [hr0]
    ring

/-- The actual weighted scalar orbit has the nonsingular derivative. -/
theorem hasDerivAt_weighted_multiplier {t r : ℝ} (ht : 0 < t)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => r * multiplier s r) (weightedDerivative t r) t := by
  exact ((hasDerivAt_multiplier ht r).const_mul r).congr_deriv
    (weighted_timeDerivative ht hr)

private theorem multiplier_jointContinuousOn :
    ContinuousOn (fun p : ℝ × ℝ => multiplier p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hdiv : ContinuousOn (fun p : ℝ × ℝ => p.2 / p.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    apply continuous_snd.continuousOn.div continuous_fst.continuousOn
    intro p hp
    exact hp.1.ne'
  have hc := (Real.continuous_exp.comp continuous_fst).continuousOn.mul
    (((expNegInvGlue.contDiff (n := 0)).continuous).comp_continuousOn hdiv)
  apply hc.congr
  intro p hp
  change multiplier p.1 p.2 = Real.exp p.1 * expNegInvGlue (p.2 / p.1)
  dsimp only [DirichletHeatMultiplier.multiplier]
  rw [ite_eq_right hp.1.ne']

/-- Joint continuity of the SAME nonsingular weighted derivative at every positive time. -/
theorem continuousOn_weightedDerivative :
    ContinuousOn (fun p : ℝ × ℝ => weightedDerivative p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  exact ((continuous_const.sub continuous_snd).neg.continuousOn).mul
    multiplier_jointContinuousOn

/-- Compactness derives uniform convergence of the actual weighted derivatives as time varies. -/
theorem tendstoUniformlyOn_weightedDerivative {t : ℝ} (ht : 0 < t) :
    TendstoUniformlyOn (fun s r : ℝ => weightedDerivative s r)
      (weightedDerivative t) (𝓝 t) (Icc (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun p : ℝ × Icc (0 : ℝ) 1 =>
      weightedDerivative p.1 p.2) (Ioi (0 : ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1))) := by
    apply continuousOn_weightedDerivative.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    intro p hp
    exact ⟨hp.1, mem_univ _⟩
  have hu := ContinuousOn.tendstoUniformly
    (f := fun (s : ℝ) (r : Icc (0 : ℝ) 1) => weightedDerivative s r)
    (Ioi_mem_nhds ht) hc
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hu

/-- A true uniform weighted first-order remainder bound, with every uniformity premise derived. -/
theorem eventually_uniform_weighted_remainder {t : ℝ} (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ r ∈ Icc (0 : ℝ) 1,
      ‖r * multiplier s r - r * multiplier t r - (s - t) * weightedDerivative t r‖ ≤
        ε * ‖s - t‖ := by
  have hu := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_weightedDerivative ht)) ε hε
  have hgood : {s : ℝ | 0 < s ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      ‖weightedDerivative s r - weightedDerivative t r‖ ≤ ε} ∈ 𝓝 t := by
    filter_upwards [eventually_gt_nhds ht, hu] with s hs he
    refine ⟨hs, ?_⟩
    intro r hr
    have h := (he r hr).le
    simpa only [Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using h
  rcases Metric.mem_nhds_iff.mp hgood with ⟨δ, hδ, hball⟩
  let J : Set ℝ := Icc (t - δ / 2) (t + δ / 2)
  have hJ : ∀ u ∈ J, 0 < u ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      ‖weightedDerivative u r - weightedDerivative t r‖ ≤ ε := by
    intro u hu
    apply hball
    change |u - t| < δ
    apply abs_lt.mpr
    dsimp only [J] at hu
    constructor <;> linarith [hu.1, hu.2]
  have htJ : t ∈ J := by
    dsimp only [J]
    constructor <;> linarith
  have hJn : J ∈ 𝓝 t := by
    apply Icc_mem_nhds
    · linarith
    · linarith
  filter_upwards [hJn] with s hs
  intro r hr
  let F : ℝ → ℝ := fun u =>
    r * multiplier u r - r * multiplier t r - (u - t) * weightedDerivative t r
  have hF : ∀ u ∈ J, HasDerivWithinAt F
      (weightedDerivative u r - weightedDerivative t r) J u := by
    intro u hu
    have hd := ((hasDerivAt_weighted_multiplier (hJ u hu).1 hr).sub_const
      (r * multiplier t r)).sub
      (((hasDerivAt_id u).sub_const t).mul_const (weightedDerivative t r))
    apply (hd.congr_deriv ?_).hasDerivWithinAt
    ring
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF
    (fun u hu => (hJ u hu).2 r hr) (convex_Icc (t - δ / 2) (t + δ / 2)) htJ hs
  simpa only [F, sub_self, zero_mul, sub_zero] using hbound

end NumStability.Analysis.InnerProductSpace.DirichletHeatMultiplierDerivative
