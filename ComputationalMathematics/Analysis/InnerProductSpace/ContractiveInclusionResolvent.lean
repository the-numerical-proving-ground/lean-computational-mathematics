import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All positive variational steps from a genuine contractive Hilbert inclusion

On the SAME original real Hilbert norms the literal form
`h * inner u w + (1-h) * inner (I u) (I w)` is coercive with constant
`min h 1` for every positive step. Actual Lax--Milgram constructs its inverse,
the energy solution and the bounded step resolvent. The variational identity,
uniqueness and original target-norm contraction are derived. A vector fixed
by the actual step-one operator `I I*` is fixed at EVERY positive step, by
adjoint duality and variational uniqueness. No positivity, unit fixing,
Markov, resolvent or form profile is supplied as a final conclusion.
-/

noncomputable section
set_option autoImplicit false
open scoped Topology

namespace NumStability.Analysis.InnerProductSpace.ContractiveInclusionResolvent

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The actual bounded step form, using the existing Hilbert pairings. -/
def stepForm (I : H →L[ℝ] K) (h : ℝ) : H →L[ℝ] H →L[ℝ] ℝ :=
  h • (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) +
    (1 - h) • (innerSL ℝ : K →L[ℝ] K →L[ℝ] ℝ).bilinearComp I I

/-- Literal evaluation of the actual step form. -/
theorem stepForm_apply (I : H →L[ℝ] K) (h : ℝ) (u w : H) :
    stepForm I h u w = h * inner ℝ u w + (1 - h) * inner ℝ (I u) (I w) := by
  rfl

/-- Original-norm contractivity proves actual coercivity for every positive step. -/
theorem stepForm_coercive (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) : IsCoercive (stepForm I h) := by
  refine ⟨min h 1, lt_min hh zero_lt_one, ?_⟩
  intro u
  rw [stepForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hI u)
  by_cases hh1 : h ≤ 1
  · rw [min_eq_left hh1]
    have hp := mul_nonneg (sub_nonneg.mpr hh1) (sq_nonneg ‖I u‖)
    nlinarith only [hp]
  · have hh1' : 1 ≤ h := (lt_of_not_ge hh1).le
    rw [min_eq_right hh1']
    have hp := mul_nonneg (sub_nonneg.mpr hh1') (sub_nonneg.mpr hn)
    nlinarith only [hp]

variable [CompleteSpace H]

/-- The genuine Lax--Milgram equivalence associated with the actual step form. -/
def stepEquiv (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) : H ≃L[ℝ] H :=
  (stepForm_coercive I hI h hh).continuousLinearEquivOfBilin

/-- Actual Lax--Milgram identifies the operator pairing with the given bounded form. -/
theorem stepEquiv_pairing (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) (u w : H) :
    inner ℝ (stepEquiv I hI h hh u) w = stepForm I h u w :=
  (stepForm_coercive I hI h hh).continuousLinearEquivOfBilin_apply u w

variable [CompleteSpace K]

/-- The actual energy solution, obtained by applying the actual inverse to the actual adjoint. -/
def energySolution (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) : K →L[ℝ] H :=
  (stepEquiv I hI h hh).symm.toContinuousLinearMap.comp I.adjoint

/-- The bounded target-space resolvent, with no desired variational law assumed. -/
def stepResolvent (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) : K →L[ℝ] K :=
  I.comp (energySolution I hI h hh)

/-- The constructed inverse and actual adjoint prove the genuine variational identity. -/
theorem energySolution_variational (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) (f : K) (w : H) :
    stepForm I h (energySolution I hI h hh f) w = inner ℝ f (I w) := by
  change stepForm I h ((stepEquiv I hI h hh).symm (I.adjoint f)) w = _
  rw [← stepEquiv_pairing I hI h hh, (stepEquiv I hI h hh).apply_symm_apply]
  exact I.adjoint_inner_left w f

/-- The actual Lax--Milgram equivalence proves uniqueness of the variational solution. -/
theorem energySolution_unique (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) (f : K) (u : H)
    (hu : ∀ w : H, stepForm I h u w = inner ℝ f (I w)) :
    u = energySolution I hI h hh f := by
  apply (stepEquiv I hI h hh).injective
  apply ext_inner_right ℝ
  intro w
  rw [stepEquiv_pairing I hI h hh, stepEquiv_pairing I hI h hh, hu w,
    energySolution_variational I hI h hh]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem image_norm_sq_le_form (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) (u : H) : ‖I u‖ ^ 2 ≤ stepForm I h u u := by
  rw [stepForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hI u)
  have hp := mul_nonneg hh.le (sub_nonneg.mpr hn)
  nlinarith only [hp]

/-- Each genuinely constructed positive-step resolvent contracts the SAME target Hilbert norm. -/
theorem stepResolvent_norm_le (I : H →L[ℝ] K) (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖)
    (h : ℝ) (hh : 0 < h) (f : K) : ‖stepResolvent I hI h hh f‖ ≤ ‖f‖ := by
  have hs := image_norm_sq_le_form I hI h hh (energySolution I hI h hh f)
  rw [energySolution_variational] at hs
  have hi := real_inner_le_norm f (I (energySolution I hI h hh f))
  change ‖I (energySolution I hI h hh f)‖ ≤ ‖f‖
  by_contra hnot
  have hlt : ‖f‖ < ‖I (energySolution I hI h hh f)‖ := lt_of_not_ge hnot
  have hy : 0 < ‖I (energySolution I hI h hh f)‖ := lt_of_le_of_lt (norm_nonneg f) hlt
  have hp := mul_pos (sub_pos.mpr hlt) hy
  nlinarith only [hs, hi, hp]

/-- Actual step-one fixed vectors are fixed at every positive step, by adjoint duality;
the actual geometric unit theorem can discharge this premise. -/
theorem stepResolvent_fixed_of_step_one_fixed (I : H →L[ℝ] K)
    (hI : ∀ u : H, ‖I u‖ ≤ ‖u‖) (h : ℝ) (hh : 0 < h) (v : K)
    (hfixed : I (I.adjoint v) = v) : stepResolvent I hI h hh v = v := by
  have hu : I.adjoint v = energySolution I hI h hh v := by
    apply energySolution_unique I hI h hh v (I.adjoint v)
    intro w
    rw [stepForm_apply, hfixed, ContinuousLinearMap.adjoint_inner_left]
    ring
  change I (energySolution I hI h hh v) = v
  rw [← hu]
  exact hfixed

end NumStability.Analysis.InnerProductSpace.ContractiveInclusionResolvent
