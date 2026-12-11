import ComputationalMathematics.Analysis.Calculus.FirstOrderTaylor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum

/-!
# Actual integral Taylor calculus on real L2

A genuine scalar derivative with a globally Lipschitz
derivative and both zero normalizations has quadratic growth. Its integral is
therefore finite on every real L2 space, for an arbitrary measure. The actual
scalar Taylor estimate gives a quadratic L2 remainder and the genuine Frechet
derivative of the integral functional. Its coefficient is a scalar L2 function,
not a completed spatial gradient or a geometric chain-rule assumption.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace NumStability.MeasureTheory.Function.L2IntegralTaylor

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The literal ordinary integral; finiteness is derived below on its full L2 domain. -/
def functional (F : ℝ → ℝ) (u : Lp ℝ 2 μ) : ℝ := ∫ x, F (u x) ∂μ

/-- The actual scalar derivative coefficient constructed in the original L2 space. -/
def derivativeCoefficient (F' : ℝ → ℝ) (K : ℝ≥0) (hLip : LipschitzWith K F')
    (hF'0 : F' 0 = 0) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (hLip.comp_memLp hF'0 (Lp.memLp u)).toLp (fun x => F' (u x))

private theorem derivativeCoefficient_coeFn (F' : ℝ → ℝ) (K : ℝ≥0)
    (hLip : LipschitzWith K F') (hF'0 : F' 0 = 0) (u : Lp ℝ 2 μ) :
    (derivativeCoefficient μ F' K hLip hF'0 u : α → ℝ) =ᵐ[μ] fun x => F' (u x) :=
  (hLip.comp_memLp hF'0 (Lp.memLp u)).coeFn_toLp

/-- The genuine bounded real-linear integral derivative, using the existing Hilbert pairing. -/
def functionalDerivative (F' : ℝ → ℝ) (K : ℝ≥0) (hLip : LipschitzWith K F')
    (hF'0 : F' 0 = 0) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (derivativeCoefficient μ F' K hLip hF'0 u)

/-- Actual scalar quadratic growth proves ordinary integrability for every L2 input. -/
theorem integrable_comp (F F' : ℝ → ℝ) (K : ℝ≥0) (hF0 : F 0 = 0)
    (hF'0 : F' 0 = 0) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hLip : LipschitzWith K F') (u : Lp ℝ 2 μ) : Integrable (fun x => F (u x)) μ := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hLip' (x y : ℝ) : |F' x - F' y| ≤ (K : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hLip.dist_le_mul x y
  apply ((Lp.memLp u).integrable_sq.const_mul (K : ℝ)).mono'
    (hFc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  apply Filter.Eventually.of_forall
  intro x
  have ht := NumStability.firstOrderTaylorError_le_of_lipschitzDeriv F F' (K : ℝ)
    0 (u x) K.property hF hLip'
  simpa only [hF0, hF'0, zero_mul, zero_add, sub_zero, Real.norm_eq_abs] using ht

/-- The constructed derivative is exactly the actual integral pairing with the scalar coefficient. -/
theorem functionalDerivative_apply (F' : ℝ → ℝ) (K : ℝ≥0)
    (hLip : LipschitzWith K F') (hF'0 : F' 0 = 0) (u v : Lp ℝ 2 μ) :
    functionalDerivative μ F' K hLip hF'0 u v = ∫ x, F' (u x) * v x ∂μ := by
  change inner ℝ (derivativeCoefficient μ F' K hLip hF'0 u) v = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [derivativeCoefficient_coeFn μ F' K hLip hF'0 u] with x hx
  change v x * derivativeCoefficient μ F' K hLip hF'0 u x = F' (u x) * v x
  rw [hx, mul_comm]

/-- The genuine scalar Taylor estimate integrates to a quadratic bound in the original L2 norm. -/
theorem norm_remainder_le (F F' : ℝ → ℝ) (K : ℝ≥0) (hF0 : F 0 = 0)
    (hF'0 : F' 0 = 0) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hLip : LipschitzWith K F') (u v : Lp ℝ 2 μ) :
    ‖functional μ F v - functional μ F u - functionalDerivative μ F' K hLip hF'0 u (v - u)‖ ≤
      (K : ℝ) * ‖v - u‖ ^ 2 := by
  have hFu := integrable_comp μ F F' K hF0 hF'0 hF hLip u
  have hFv := integrable_comp μ F F' K hF0 hF'0 hF hLip v
  have hp : Integrable (fun x => F' (u x) * (v x - u x)) μ := by
    have hi := L2.integrable_inner (𝕜 := ℝ) (derivativeCoefficient μ F' K hLip hF'0 u) (v - u)
    change Integrable (fun x => (v - u) x * derivativeCoefficient μ F' K hLip hF'0 u x) μ at hi
    apply hi.congr
    filter_upwards [Lp.coeFn_sub v u, derivativeCoefficient_coeFn μ F' K hLip hF'0 u] with x hx hg
    rw [hx, Pi.sub_apply, hg, mul_comm]
  have hs : Integrable (fun x => (v x - u x) ^ 2) μ := by
    apply ((Lp.memLp (v - u)).integrable_sq).congr
    filter_upwards [Lp.coeFn_sub v u] with x hx
    rw [hx, Pi.sub_apply]
  have hlin : functionalDerivative μ F' K hLip hF'0 u (v - u) =
      ∫ x, F' (u x) * (v x - u x) ∂μ := by
    rw [functionalDerivative_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v u] with x hx
    rw [hx, Pi.sub_apply]
  let R : α → ℝ := fun x => F (v x) - F (u x) - F' (u x) * (v x - u x)
  have hsplit : (∫ x, R x ∂μ) =
      (∫ x, F (v x) ∂μ) - (∫ x, F (u x) ∂μ) -
        (∫ x, F' (u x) * (v x - u x) ∂μ) := by
    calc
      _ = (∫ x, F (v x) - F (u x) ∂μ) - (∫ x, F' (u x) * (v x - u x) ∂μ) :=
        integral_sub (hFv.sub hFu) hp
      _ = _ := by rw [integral_sub hFv hFu]
  have he : functional μ F v - functional μ F u -
      functionalDerivative μ F' K hLip hF'0 u (v - u) = ∫ x, R x ∂μ := by
    rw [hlin]
    exact hsplit.symm
  have hsq : (∫ x, (v x - u x) ^ 2 ∂μ) = ‖v - u‖ ^ 2 := by
    calc
      _ = ∫ x, ((v - u) x) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub v u] with x hx
        rw [hx, Pi.sub_apply]
      _ = inner ℝ (v - u) (v - u) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [] with x
        change ((v - u) x) ^ 2 = (v - u) x * (v - u) x
        ring
      _ = ‖v - u‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hb : ‖∫ x, R x ∂μ‖ ≤ ∫ x, (K : ℝ) * (v x - u x) ^ 2 ∂μ := by
    apply norm_integral_le_of_norm_le (hs.const_mul (K : ℝ))
    apply Filter.Eventually.of_forall
    intro x
    have hLip' (y z : ℝ) : |F' y - F' z| ≤ (K : ℝ) * |y - z| := by
      simpa only [Real.dist_eq] using hLip.dist_le_mul y z
    have ht := NumStability.firstOrderTaylorError_le_of_lipschitzDeriv F F' (K : ℝ)
      (u x) (v x) K.property hF hLip'
    rw [Real.norm_eq_abs]
    change |F (v x) - F (u x) - F' (u x) * (v x - u x)| ≤ _
    have hr : F (v x) - F (u x) - F' (u x) * (v x - u x) =
        F (v x) - (F (u x) + F' (u x) * (v x - u x)) := by ring
    rw [hr]
    exact ht
  rw [integral_const_mul, hsq] at hb
  rw [he]
  exact hb

/-- The ordinary integral functional has its derived Frechet derivative on every real L2 space. -/
theorem hasFDerivAt_functional (F F' : ℝ → ℝ) (K : ℝ≥0) (hF0 : F 0 = 0)
    (hF'0 : F' 0 = 0) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hLip : LipschitzWith K F') (u : Lp ℝ 2 μ) :
    HasFDerivAt (functional μ F) (functionalDerivative μ F' K hLip hF'0 u) u := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hK : 0 < (K : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (NNReal.coe_nonneg K) zero_lt_one
  filter_upwards [Metric.ball_mem_nhds u (div_pos hε hK)] with v hv
  have hd : ‖v - u‖ < ε / ((K : ℝ) + 1) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hv
  have hfactor : (K : ℝ) * ‖v - u‖ ≤ ε := by
    have hh := (lt_div_iff₀ hK).mp hd
    nlinarith [norm_nonneg (v - u)]
  calc
    _ ≤ (K : ℝ) * ‖v - u‖ ^ 2 := norm_remainder_le μ F F' K hF0 hF'0 hF hLip u v
    _ = ((K : ℝ) * ‖v - u‖) * ‖v - u‖ := by ring
    _ ≤ ε * ‖v - u‖ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)

end NumStability.MeasureTheory.Function.L2IntegralTaylor
