import ComputationalMathematics.Analysis.Calculus.CumulativeIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Actual primitives for one-dimensional weak derivative arguments

This is a bounded proof prerequisite, not a completed
weak-derivative representation theorem. The existing actual cumulative
integral of a smooth integrable test is smooth. When the test is supported
inside a bounded interval and has total integral zero, that literal primitive
has compact support in the closed interval. Its actual classical derivative
is the original test. This supplies admissible antiderivatives of mean-zero
tests for proving that zero weak derivative implies an a.e. constant.
For an ordinary integrable forcing term the literal interval primitive is
also genuinely absolutely continuous with the forcing as its a.e. derivative,
using the pinned Lebesgue differentiation theorem. No regularity of an
unrelated momentum or of a curve derivative is assumed or asserted.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
namespace NumStability.Analysis.Calculus.WeakDerivativePrimitives

/-- Actual higher regularity of the already constructed cumulative integral,
proved from its genuine derivative rather than an antiderivative callback. -/
theorem contDiff_cumulativeIntegral (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hi : Integrable f) : ContDiff ℝ ∞ (cumulativeIntegral f) := by
  have hd : ∀ x, HasDerivAt (cumulativeIntegral f) (f x) x :=
    hasDerivAt_cumulativeIntegral f hf.continuous hi
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have he : deriv (cumulativeIntegral f) = f := funext fun x => (hd x).deriv
  rw [he]
  exact hf

/-- The actual cumulative primitive vanishes on both sides of the support
interval when the original test has total integral zero. -/
theorem tsupport_cumulativeIntegral_subset (f : ℝ → ℝ) (c d : ℝ)
    (hsupp : support f ⊆ Ioo c d) (hzero : (∫ t, f t) = 0) :
    tsupport (cumulativeIntegral f) ⊆ Icc c d := by
  apply closure_minimal ?_ isClosed_Icc
  intro x hx
  by_cases hcx : c ≤ x
  · by_cases hxd : x ≤ d
    · exact ⟨hcx, hxd⟩
    · exfalso
      apply hx
      change (∫ t in Iic x, f t) = 0
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hzero]
      intro t ht
      by_contra hft
      have htd : t < d := (hsupp hft).2
      have htx : t ≤ x := htd.le.trans (le_of_not_ge hxd)
      exact ht htx
  · exfalso
    apply hx
    change (∫ t in Iic x, f t) = 0
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    by_contra hft
    have hct : c < t := (hsupp hft).1
    exact (not_le.mp hcx).not_ge (hct.le.trans ht)

/-- A genuine smooth zero-mean test has a genuine smooth compactly supported
primitive. The closed support interval can lie strictly inside any intended
open test domain; no primitive or support profile is supplied. -/
theorem exists_smooth_compact_primitive (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (c d : ℝ) (hsupp : support f ⊆ Ioo c d) (hzero : (∫ t, f t) = 0) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ HasCompactSupport P ∧
      tsupport P ⊆ Icc c d ∧ ∀ t, HasDerivAt P (f t) t := by
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun t ht => ⟨(hsupp ht).1.le, (hsupp ht).2.le⟩)
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hP := tsupport_cumulativeIntegral_subset f c d hsupp hzero
  refine ⟨cumulativeIntegral f, contDiff_cumulativeIntegral f hf hi, ?_, hP,
    hasDerivAt_cumulativeIntegral f hf.continuous hi⟩
  change IsCompact (tsupport (cumulativeIntegral f))
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hP

/-- Actual locally reconstructed force primitives need only integrability:
absolute continuity and their a.e. classical derivative are conclusions. -/
theorem intervalPrimitive_absolutelyContinuous_ae_hasDerivAt (F : ℝ → ℝ)
    (a b : ℝ) (hF : IntervalIntegrable F volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, F s) a b ∧
      (∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun t => ∫ s in a..t, F s) (F t) t) := by
  refine ⟨hF.absolutelyContinuousOnInterval_intervalIntegral (by simp), ?_⟩
  filter_upwards [hF.ae_hasDerivAt_integral] with t ht hmem
  exact ht hmem a (by simp)

end NumStability.Analysis.Calculus.WeakDerivativePrimitives
