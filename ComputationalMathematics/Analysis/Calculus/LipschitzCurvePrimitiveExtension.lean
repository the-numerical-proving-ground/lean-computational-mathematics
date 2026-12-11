import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.ProjIcc

/-!
# Genuine C1 primitive extensions of Lipschitz finite-coordinate curves

An ordinary original-Pi globally Lipschitz curve whose
ordinary derivative agrees a.e. with an actual continuous vector on a closed
interval equals that vector's primitive there. This follows componentwise
from the genuine scalar AC fundamental theorem and actual Rademacher.
The continuous vector is extended by actual projIcc, and its actual primitive
constructs a global C1 extension agreeing with the original curve on the
whole closed interval, with the required ordinary derivative even at its
endpoints. No differentiability of the original clipped curve at endpoints
is asserted. No extension or endpoint derivative is an assumed callback.
All original finite Pi norms, empty indices and degenerate intervals are
retained. Geometry must discharge the actual AE/continuity hypotheses.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace NumStability.Analysis.Calculus.LipschitzCurvePrimitiveExtension

variable {ι : Type*} [Fintype ι]

/-- Genuine primitive equality on the full closed interval, requiring no
original endpoint derivative and retaining the degenerate interval. -/
theorem integral_representation_of_lipschitz_ae_deriv
    (Q V : ℝ → (ι → ℝ)) (K : ℝ≥0) (hQ : LipschitzWith K Q)
    (l r : ℝ) (hlr : l ≤ r)
    (hAE : ∀ᵐ s, s ∈ Ioo l r → deriv Q s = V s) :
    ∀ (i : ι) (t : ℝ), t ∈ Icc l r → Q t i = Q l i + ∫ s in l..t, V s i := by
  have hneL : ∀ᵐ s : ℝ, s ≠ l := by simp [ae_iff, measure_singleton]
  have hneR : ∀ᵐ s : ℝ, s ≠ r := by simp [ae_iff, measure_singleton]
  intro i t ht
  let A : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hac : AbsolutelyContinuousOnInterval (fun s => Q s i) l r := by
    change AbsolutelyContinuousOnInterval (A ∘ Q) l r
    exact (A.lipschitzWith.comp hQ).lipschitzOnWith.absolutelyContinuousOnInterval
  have hsub : uIcc l t ⊆ uIcc l r := by
    rw [uIcc_of_le ht.1, uIcc_of_le hlr]
    intro s hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hftc := (hac.mono hsub).integral_deriv_eq_sub
  have he : (∫ s in l..t, deriv (fun u => Q u i) s) = ∫ s in l..t, V s i := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hQ.ae_differentiableAt, hAE, hneL, hneR] with s hs hv hsl hsr hmem
    have hscc : s ∈ Icc l r := by
      have := hsub (uIoc_subset_uIcc hmem)
      simpa only [uIcc_of_le hlr] using this
    have hsopen : s ∈ Ioo l r :=
      ⟨lt_of_le_of_ne hscc.1 (Ne.symm hsl), lt_of_le_of_ne hscc.2 hsr⟩
    have hcoord := (hasDerivAt_pi.mp hs.hasDerivAt) i
    exact hcoord.deriv.trans (congrFun (hv hsopen) i)
  rw [he] at hftc
  linarith

/-- Construct, rather than assume, a genuine global C1 extension with actual
endpoint derivatives, by the continuous clipped vector's true primitive. -/
theorem exists_C1_primitive_extension
    (Q V : ℝ → (ι → ℝ)) (K : ℝ≥0) (hQ : LipschitzWith K Q)
    (l r : ℝ) (hlr : l ≤ r) (hV : ContinuousOn V (Icc l r))
    (hAE : ∀ᵐ s, s ∈ Ioo l r → deriv Q s = V s) :
    ∃ Qext : ℝ → (ι → ℝ), ContDiff ℝ 1 Qext ∧ EqOn Qext Q (Icc l r) ∧
      ∀ t ∈ Icc l r, HasDerivAt Qext (V t) t := by
  let H : ℝ → (ι → ℝ) := fun t => V (projIcc l r hlr t)
  have hH : Continuous H := by
    change Continuous ((Icc l r).domRestrict V ∘ projIcc l r hlr)
    exact hV.domRestrict.comp continuous_projIcc
  let Qext : ℝ → (ι → ℝ) := fun t i => Q l i + ∫ s in l..t, H s i
  have hd (t : ℝ) : HasDerivAt Qext (H t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi : Continuous (fun s => H s i) := (continuous_apply i).comp hH
    have hdi := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable l t)
      (hi.stronglyMeasurableAtFilter volume (𝓝 t)) hi.continuousAt
    exact hdi.const_add (Q l i)
  have hC1 : ContDiff ℝ 1 Qext := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    have he : deriv Qext = H := funext fun t => (hd t).deriv
    rw [he]
    exact hH
  have hrep := integral_representation_of_lipschitz_ae_deriv Q V K hQ l r hlr hAE
  refine ⟨Qext, hC1, ?_, ?_⟩
  · intro t ht
    ext i
    have he : (∫ s in l..t, H s i) = ∫ s in l..t, V s i := by
      apply intervalIntegral.integral_congr_ae
      exact Filter.Eventually.of_forall fun s hmem => by
        have hs : s ∈ Icc l r := by
          have hst : s ∈ Icc l t := by
            simpa only [uIcc_of_le ht.1] using (uIoc_subset_uIcc hmem)
          exact ⟨hst.1, hst.2.trans ht.2⟩
        simp only [H, projIcc_of_mem hlr hs]
    change Q l i + (∫ s in l..t, H s i) = Q t i
    rw [he]
    exact (hrep i t ht).symm
  · intro t ht
    simpa only [H, projIcc_of_mem hlr ht] using hd t

end NumStability.Analysis.Calculus.LipschitzCurvePrimitiveExtension
