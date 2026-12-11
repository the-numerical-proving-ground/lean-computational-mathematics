import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local means and two-copy oscillation in real L2

Restriction, finite-measure means and centering are continuous linear maps
in the existing real L2 norms. Product integration identifies two-copy
squared oscillation with its second-moment formula, proving continuity.
For positive finite mass it is twice that mass times the squared centered
L2 norm. Vanishing of the centered class characterizes almost-everywhere
constancy with the actual mean.

Zero measures are allowed for means, centering and the second-moment identity.
The representative-invariance result applies without a finite-measure premise.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NumStability.MeasureTheory.LocalL2Oscillation

variable {X : Type*} [MeasurableSpace X]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The existing Mathlib restriction CLM; no L2 norm is replaced. -/
def restriction (μ : Measure X) (K : Set X) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  LpToLpRestrictCLM X ℝ ℝ μ 2 K

/-- The restriction CLM represents the same function on the restricted measure. -/
theorem restriction_ae (μ : Measure X) (K : Set X) (u : Lp ℝ 2 μ) :
    (restriction μ K u : X → ℝ) =ᵐ[μ.restrict K] u :=
  LpToLpRestrictCLM_coeFn ℝ K u

/-- Restriction is continuous for the original ambient and restricted L2 norms. -/
theorem continuous_restriction (μ : Measure X) (K : Set X) :
    Continuous (restriction μ K) := (restriction μ K).continuous

variable (ν : Measure X) [IsFiniteMeasure ν]

/-- The actual finite-measure mean, expressed by the inner-product CLM. -/
def mean : Lp ℝ 2 ν →L[ℝ] ℝ :=
  (ν.real univ)⁻¹ • innerSL ℝ (Lp.const 2 ν (1 : ℝ))

/-- Subtract the actual mean as an actual constant in the same L2 space. -/
def center : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ContinuousLinearMap.id ℝ (Lp ℝ 2 ν) - (Lp.constL 2 ν ℝ).comp (mean ν)

/-- The actual mean is continuous in the original L2 norm. -/
theorem continuous_mean : Continuous (mean ν) := (mean ν).continuous

omit [IsFiniteMeasure ν] in
/-- Literal two-copy oscillation of the chosen L2 representative. -/
def twoCopy (u : Lp ℝ 2 ν) : ℝ :=
  ∫ z : X × X, (u z.2 - u z.1) ^ 2 ∂ν.prod ν

private theorem inner_one_eq_integral (u : Lp ℝ 2 ν) :
    inner ℝ (Lp.const 2 ν (1 : ℝ)) u = ∫ x, u x ∂ν := by
  rw [← indicatorConstLp_univ]
  exact (L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top ν univ) u).trans
    (by rw [setIntegral_univ])

/-- The mean CLM is the literal mass-normalized Bochner integral. -/
theorem mean_apply (u : Lp ℝ 2 ν) :
    mean ν u = (ν.real univ)⁻¹ * ∫ x, u x ∂ν := by
  change (ν.real univ)⁻¹ * inner ℝ (Lp.const 2 ν (1 : ℝ)) u = _
  rw [inner_one_eq_integral]

/-- The centered L2 class has the expected actual representative. -/
theorem center_ae (u : Lp ℝ 2 ν) :
    (center ν u : X → ℝ) =ᵐ[ν] fun x => u x - mean ν u := by
  change (u - Lp.const 2 ν (mean ν u) : Lp ℝ 2 ν) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_sub u (Lp.const 2 ν (mean ν u)),
    Lp.coeFn_const (p := 2) (μ := ν) (c := mean ν u)] with x hx hc
  change (u - Lp.const 2 ν (mean ν u)) x = u x - (Lp.const 2 ν (mean ν u)) x at hx
  exact hx.trans (congrArg (fun r : ℝ => u x - r) hc)

omit [IsFiniteMeasure ν] in
private theorem norm_sq_eq_integral (u : Lp ℝ 2 ν) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change inner ℝ (u x) (u x) = (u x) ^ 2
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem l2_integrable (u : Lp ℝ 2 ν) : Integrable (u : X → ℝ) ν :=
  MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp u)

private theorem pair_sq_integrable {f : X → ℝ} (hf : MemLp f 2 ν) :
    Integrable (fun z : X × X => (f z.2 - f z.1) ^ 2) (ν.prod ν) := by
  have hi : Integrable f ν := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  have hsq := hf.integrable_sq
  have h := ((hsq.comp_snd ν).add (hsq.comp_fst ν)).sub ((hi.mul_prod hi).const_mul 2)
  apply h.congr
  exact Eventually.of_forall fun z => by
    change (f z.2) ^ 2 + (f z.1) ^ 2 - 2 * (f z.1 * f z.2) =
      (f z.2 - f z.1) ^ 2
    ring

private theorem integral_pair_sq {f : X → ℝ} (hf : MemLp f 2 ν) :
    (∫ z : X × X, (f z.2 - f z.1) ^ 2 ∂ν.prod ν) =
      2 * (ν.real univ * (∫ x, (f x) ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) := by
  have hi : Integrable f ν := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  have hsq := hf.integrable_sq
  have hsum : Integrable (fun z : X × X => (f z.2) ^ 2 + (f z.1) ^ 2) (ν.prod ν) :=
    (hsq.comp_snd ν).add (hsq.comp_fst ν)
  have hcross : Integrable (fun z : X × X => 2 * (f z.1 * f z.2)) (ν.prod ν) :=
    (hi.mul_prod hi).const_mul 2
  calc
    _ = ∫ z : X × X, ((f z.2) ^ 2 + (f z.1) ^ 2) - 2 * (f z.1 * f z.2)
          ∂ν.prod ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring
    _ = ((ν.real univ * ∫ x, (f x) ^ 2 ∂ν) +
          (ν.real univ * ∫ x, (f x) ^ 2 ∂ν)) -
          2 * ((∫ x, f x ∂ν) * ∫ x, f x ∂ν) := by
      rw [integral_sub hsum hcross,
        integral_add (hsq.comp_snd ν) (hsq.comp_fst ν), integral_const_mul,
        integral_fun_snd (fun x : X => (f x) ^ 2),
        integral_fun_fst (fun x : X => (f x) ^ 2), integral_prod_mul f f]
      simp only [smul_eq_mul]
    _ = _ := by ring

/-- Every actual real L2 class has an integrable literal two-copy integrand. -/
theorem twoCopy_integrable (u : Lp ℝ 2 ν) :
    Integrable (fun z : X × X => (u z.2 - u z.1) ^ 2) (ν.prod ν) :=
  pair_sq_integrable ν (Lp.memLp u)

/-- Product Fubini gives the actual second-moment identity without mass positivity. -/
theorem twoCopy_eq_secondMoment (u : Lp ℝ 2 ν) :
    twoCopy ν u = 2 * (ν.real univ * ‖u‖ ^ 2 -
      (inner ℝ (Lp.const 2 ν (1 : ℝ)) u) ^ 2) := by
  rw [twoCopy, integral_pair_sq ν (Lp.memLp u),
    ← norm_sq_eq_integral, inner_one_eq_integral]

/-- In particular the ACTUAL two-copy product integral is continuous on real L2. -/
theorem continuous_twoCopy : Continuous (twoCopy ν) := by
  have h : Continuous (fun u : Lp ℝ 2 ν =>
      2 * (ν.real univ * ‖u‖ ^ 2 -
        (inner ℝ (Lp.const 2 ν (1 : ℝ)) u) ^ 2)) :=
    continuous_const.mul ((continuous_const.mul (continuous_norm.pow 2)).sub
      ((innerSL ℝ (Lp.const 2 ν (1 : ℝ))).continuous.pow 2))
  exact h.congr fun u => (twoCopy_eq_secondMoment ν u).symm

private theorem center_norm_sq (u : Lp ℝ 2 ν) :
    ‖center ν u‖ ^ 2 = ‖u‖ ^ 2 - 2 * mean ν u * (∫ x, u x ∂ν) +
      ν.real univ * (mean ν u) ^ 2 := by
  have hi := l2_integrable ν u
  have hsq := (Lp.memLp u).integrable_sq
  have hdiff : Integrable (fun x => (u x) ^ 2 - (2 * mean ν u) * u x) ν :=
    hsq.sub (hi.const_mul _)
  rw [norm_sq_eq_integral ν (center ν u)]
  calc
    _ = ∫ x, (u x - mean ν u) ^ 2 ∂ν :=
      integral_congr_ae ((center_ae ν u).mono fun _ hx => congrArg (fun r : ℝ => r ^ 2) hx)
    _ = ∫ x, ((u x) ^ 2 - (2 * mean ν u) * u x) + (mean ν u) ^ 2 ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = (∫ x, (u x) ^ 2 ∂ν) - (2 * mean ν u) * (∫ x, u x ∂ν) +
          ν.real univ * (mean ν u) ^ 2 := by
      rw [integral_add hdiff (integrable_const _),
        integral_sub hsq (hi.const_mul _), integral_const_mul, integral_const]
      rfl
    _ = _ := by rw [← norm_sq_eq_integral]

/-- For positive finite mass, actual two-copy oscillation is exactly the
centered L2 squared norm times twice the actual mass. -/
theorem twoCopy_eq_center_norm (hν : 0 < ν.real univ) (u : Lp ℝ 2 ν) :
    twoCopy ν u = 2 * ν.real univ * ‖center ν u‖ ^ 2 := by
  rw [twoCopy_eq_secondMoment, center_norm_sq, inner_one_eq_integral]
  simp_rw [mean_apply]
  field_simp [ne_of_gt hν]
  ring

/-- An actual L2 zero after centering is precisely AE constancy with the
literal local mean, without any separate representative or kernel premise. -/
theorem center_eq_zero_iff (u : Lp ℝ 2 ν) :
    center ν u = 0 ↔ (u : X → ℝ) =ᵐ[ν] fun _ => mean ν u := by
  constructor
  · intro hz
    have h := center_ae ν u
    rw [hz] at h
    filter_upwards [h, Lp.coeFn_zero ℝ 2 ν] with x hx h0
    change (0 : Lp ℝ 2 ν) x = u x - mean ν u at hx
    change (0 : Lp ℝ 2 ν) x = 0 at h0
    linarith
  · intro h
    apply Lp.ext
    filter_upwards [center_ae ν u, h, Lp.coeFn_zero ℝ 2 ν] with x hx hu h0
    change (center ν u) x = (0 : Lp ℝ 2 ν) x
    change (0 : Lp ℝ 2 ν) x = 0 at h0
    rw [hx, hu, sub_self, h0]

omit [IsFiniteMeasure ν] in
/-- Replacing a raw function by the same actual L2 class preserves the literal
product integral; genuine quasi-measure-preserving projections supply both AE facts. -/
theorem twoCopy_eq_of_ae (u : Lp ℝ 2 ν) (f : X → ℝ)
    (hf : (u : X → ℝ) =ᵐ[ν] f) :
    twoCopy ν u = ∫ z : X × X, (f z.2 - f z.1) ^ 2 ∂ν.prod ν := by
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hf,
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hf] with z hz₁ hz₂
  change (u z.2 - u z.1) ^ 2 = (f z.2 - f z.1) ^ 2
  rw [hz₁, hz₂]

end NumStability.MeasureTheory.LocalL2Oscillation
