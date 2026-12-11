import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Herbst integration on arbitrary probability spaces

This is the analytic entropy-to-Laplace step only. It does not assume or assert
any geometric log-Sobolev inequality, Ricci bound, or concentration conclusion.
Exponential integrability and the actual integral entropy inequality are explicit
premises of this intermediate theorem. No finite-carrier representation is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace NumStability.Probability.Herbst

/-- Integral entropy, with the usual ordinary real integrals. Its uses below
supply the integrability of the exponential and its logarithmic product. -/
def entropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  (∫ ω, Z ω * Real.log (Z ω) ∂μ) -
    (∫ ω, Z ω ∂μ) * Real.log (∫ ω, Z ω ∂μ)

section Calculus

/-- The real-variable integration step: a differential entropy inequality
controls the log-Laplace function using its actual derivative at zero. -/
theorem quadratic_bound_of_differential
    (F F' : ℝ → ℝ) (c : ℝ) (hF : ∀ t, HasDerivAt F (F' t) t)
    (hF0 : F 0 = 0)
    (hdiff : ∀ t, 0 < t → t * F' t - F t ≤ c * t ^ 2) :
    ∀ t, 0 < t → F t ≤ t * F' 0 + c * t ^ 2 := by
  let G : ℝ → ℝ := fun t => F t / t - c * t
  have hG : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt G ((F' t * t - F t) / t ^ 2 - c) t := by
    intro t ht
    have hd := ((hF t).div (hasDerivAt_id t) (ne_of_gt ht)).sub
      ((hasDerivAt_id t).const_mul c)
    simpa [G] using! hd
  have hanti : AntitoneOn G (Set.Ioi (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (D := Set.Ioi (0 : ℝ)) (f := G)
      (f' := fun t => (F' t * t - F t) / t ^ 2 - c)
      (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · intro t ht
      exact (hG t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hG t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have hh : (F' t * t - F t) / t ^ 2 ≤ c := by
        apply (div_le_iff₀ (sq_pos_of_pos ht)).2
        simpa only [mul_comm] using hdiff t ht
      linarith
  have hlimBase : Tendsto (fun t : ℝ => F t / t)
      (𝓝[>] 0) (𝓝 (F' 0)) := by
    simpa [hF0, div_eq_mul_inv, mul_comm] using
      (hF 0).tendsto_slope_zero_right
  have hlimLinear : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul c
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 (F' 0)) := by
    simpa [G] using hlimBase.sub hlimLinear
  intro t ht
  have hevent : ∀ᶠ s in 𝓝[>] (0 : ℝ), G t ≤ G s := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hanti hs.1 ht hs.2.le
  have hle : G t ≤ F' 0 := ge_of_tendsto hlim hevent
  have hquot : F t / t ≤ F' 0 + c * t := by
    dsimp [G] at hle
    linarith
  have hh := (div_le_iff₀ ht).mp hquot
  nlinarith

end Calculus

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : Ω → ℝ)

omit [IsProbabilityMeasure μ] in
/-- All real exponential moments place every parameter in the actual interior
of Mathlib's exponential-integrability set. -/
theorem mem_interior_integrableExpSet_of_all
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ) (t : ℝ) :
    t ∈ interior (integrableExpSet X μ) := by
  have hset : integrableExpSet X μ = Set.univ := by
    ext s
    simp only [Set.mem_univ, iff_true]
    exact hExp s
  rw [hset, interior_univ]
  exact Set.mem_univ t

omit [IsProbabilityMeasure μ] in
/-- Exponential moments imply an actual finite ordinary mean. -/
theorem integrable_of_all_exponential_moments
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ) :
    Integrable X μ :=
  integrable_of_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_of_all μ X hExp 0)

/-- The actual log-MGF derivative is the tilted first moment divided by the
actual MGF, for every real parameter under exponential integrability. -/
theorem hasDerivAt_log_mgf_of_all
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (mgf X μ s))
      ((∫ ω, X ω * Real.exp (t * X ω) ∂μ) / mgf X μ t) t := by
  exact (hasDerivAt_mgf
    (mem_interior_integrableExpSet_of_all μ X hExp t)).log (mgf_pos (hExp t)).ne'

omit [IsProbabilityMeasure μ] in
/-- Exponential entropy is the tilted-moment expression, with no sum model. -/
theorem entropy_exp_mul (t : ℝ) :
    entropy μ (fun ω => Real.exp (t * X ω)) =
      t * (∫ ω, X ω * Real.exp (t * X ω) ∂μ) -
        mgf X μ t * Real.log (mgf X μ t) := by
  unfold entropy
  congr 1
  calc
    (∫ ω, Real.exp (t * X ω) * Real.log (Real.exp (t * X ω)) ∂μ) =
        ∫ ω, t * (X ω * Real.exp (t * X ω)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [Real.log_exp]
      ring
    _ = t * (∫ ω, X ω * Real.exp (t * X ω) ∂μ) := integral_const_mul _ _

/-- Integral exponential entropy bounds give the log-Laplace bound on any
probability space. This is conditional on entropy, not a geometric LSI theorem. -/
theorem log_mgf_le_mean_add_quadratic_of_entropy
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ)
    (c : ℝ)
    (hEnt : ∀ t : ℝ, 0 < t →
      entropy μ (fun ω => Real.exp (t * X ω)) ≤
        c * t ^ 2 * mgf X μ t) :
    ∀ t : ℝ, 0 < t →
      Real.log (mgf X μ t) ≤ t * (∫ ω, X ω ∂μ) + c * t ^ 2 := by
  let F : ℝ → ℝ := fun t => Real.log (mgf X μ t)
  let F' : ℝ → ℝ := fun t =>
    (∫ ω, X ω * Real.exp (t * X ω) ∂μ) / mgf X μ t
  have hderiv : ∀ t, HasDerivAt F (F' t) t :=
    fun t => hasDerivAt_log_mgf_of_all μ X hExp t
  have hzero : F 0 = 0 := by simp [F]
  have hmean : F' 0 = ∫ ω, X ω ∂μ := by simp [F']
  have hdiff : ∀ t, 0 < t → t * F' t - F t ≤ c * t ^ 2 := by
    intro t ht
    have hM : 0 < mgf X μ t := mgf_pos (hExp t)
    have heq : t * F' t - F t =
        entropy μ (fun ω => Real.exp (t * X ω)) / mgf X μ t := by
      rw [entropy_exp_mul μ X t]
      dsimp [F, F']
      field_simp [hM.ne']
    rw [heq]
    have hdiv := div_le_div_of_nonneg_right (hEnt t ht) hM.le
    simpa [hM.ne'] using hdiv
  simpa only [F, hmean] using
    quadratic_bound_of_differential F F' c hderiv hzero hdiff

/-- The centered exponential bound from an actual log-MGF inequality. -/
theorem integral_exp_centered_le_of_log_mgf_le (t R : ℝ)
    (hExp : Integrable (fun ω => Real.exp (t * X ω)) μ)
    (hlog : Real.log (mgf X μ t) ≤ t * (∫ ω, X ω ∂μ) + R) :
    (∫ ω, Real.exp (t * (X ω - ∫ z, X z ∂μ)) ∂μ) ≤ Real.exp R := by
  have hM : 0 < mgf X μ t := mgf_pos hExp
  have hbound : mgf X μ t ≤ Real.exp (t * (∫ ω, X ω ∂μ) + R) :=
    (Real.log_le_iff_le_exp hM).mp hlog
  have heq : (∫ ω, Real.exp (t * (X ω - ∫ z, X z ∂μ)) ∂μ) =
      Real.exp (-(t * (∫ ω, X ω ∂μ))) * mgf X μ t := by
    change _ = _ * (∫ ω, Real.exp (t * X ω) ∂μ)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  calc
    _ ≤ Real.exp (-(t * (∫ ω, X ω ∂μ))) *
        Real.exp (t * (∫ ω, X ω ∂μ) + R) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = Real.exp R := by rw [← Real.exp_add]; congr 1; ring

/-- Full positive-parameter Herbst conclusion for arbitrary probability laws. -/
theorem integral_exp_centered_le_of_entropy
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ)
    (c : ℝ)
    (hEnt : ∀ t : ℝ, 0 < t →
      entropy μ (fun ω => Real.exp (t * X ω)) ≤
        c * t ^ 2 * mgf X μ t) :
    ∀ t : ℝ, 0 < t →
      (∫ ω, Real.exp (t * (X ω - ∫ z, X z ∂μ)) ∂μ) ≤
        Real.exp (c * t ^ 2) := by
  intro t ht
  exact integral_exp_centered_le_of_log_mgf_le μ X t (c * t ^ 2) (hExp t)
    (log_mgf_le_mean_add_quadratic_of_entropy μ X hExp c hEnt t ht)

end Probability

end NumStability.Probability.Herbst
