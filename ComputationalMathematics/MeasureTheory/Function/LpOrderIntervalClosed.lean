import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Actual almost-everywhere order intervals are norm closed in real Lp

The genuine continuous positive-part map characterizes the actual AE positive
cone. Taking a translated inverse image gives every actual AE order interval,
so genuine norm limits preserve these bounds. No pointwise convergence,
subsequence selection, finite-measure assumption or Markov law is supplied.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal

namespace NumStability.MeasureTheory.Function.LpOrderIntervalClosed

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- The actual positive part fixes exactly the actual AE nonnegative functions. -/
theorem posPart_eq_self_iff (f : Lp ℝ p μ) :
    Lp.posPart f = f ↔ ∀ᵐ x ∂μ, 0 ≤ f x := by
  constructor
  · intro hf
    have hp := Lp.coeFn_posPart f
    rw [hf] at hp
    filter_upwards [hp] with x hx
    exact (le_max_right (f x) 0).trans_eq hx.symm
  · intro hf
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart f, hf] with x hx hfx
    exact hx.trans (max_eq_left hfx)

variable [Fact (1 ≤ p)]

/-- Genuine norm continuity of positive part proves closedness of the actual AE cone. -/
theorem isClosed_aeNonneg : IsClosed {f : Lp ℝ p μ | ∀ᵐ x ∂μ, 0 ≤ f x} := by
  have he : {f : Lp ℝ p μ | ∀ᵐ x ∂μ, 0 ≤ f x} =
      {f : Lp ℝ p μ | Lp.posPart f = f} := by
    ext f
    exact (posPart_eq_self_iff f).symm
  rw [he]
  exact isClosed_eq Lp.continuous_posPart continuous_id

/-- Every actual AE interval with an arbitrary real Lp upper endpoint is norm closed. -/
theorem isClosed_aeInterval (b : Lp ℝ p μ) :
    IsClosed {f : Lp ℝ p μ | ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ b x} := by
  have he : {f : Lp ℝ p μ | ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ b x} =
      {f : Lp ℝ p μ | ∀ᵐ x ∂μ, 0 ≤ f x} ∩
        (fun f : Lp ℝ p μ => b - f) ⁻¹' {f : Lp ℝ p μ | ∀ᵐ x ∂μ, 0 ≤ f x} := by
    ext f
    change (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ b x) ↔
      (∀ᵐ x ∂μ, 0 ≤ f x) ∧ (∀ᵐ x ∂μ, 0 ≤ (b - f) x)
    constructor
    · intro hf
      refine ⟨hf.mono (fun _ hx => hx.1), ?_⟩
      filter_upwards [hf, Lp.coeFn_sub b f] with x hx hsub
      rw [hsub, Pi.sub_apply]
      exact sub_nonneg.mpr hx.2
    · rintro ⟨hlo, hhi⟩
      filter_upwards [hlo, hhi, Lp.coeFn_sub b f] with x hx hy hsub
      rw [hsub, Pi.sub_apply] at hy
      exact ⟨hx, sub_nonneg.mp hy⟩
  rw [he]
  exact isClosed_aeNonneg.inter
    (isClosed_aeNonneg.preimage (continuous_const.sub continuous_id))

/-- A genuine norm limit of actual AE interval members retains the actual AE bounds. -/
theorem aeInterval_of_tendsto {β : Type*} {l : Filter β} [NeBot l]
    (b : Lp ℝ p μ) {F : β → Lp ℝ p μ} {f : Lp ℝ p μ}
    (hF : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ F i x ∧ F i x ≤ b x)
    (hf : Tendsto F l (nhds f)) : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ b x :=
  (isClosed_aeInterval b).mem_of_tendsto hf hF

end NumStability.MeasureTheory.Function.LpOrderIntervalClosed
