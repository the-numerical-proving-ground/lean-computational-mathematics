/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.Calculus.DerivativeOnFibers
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionShockSpeed
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionFanEdges

/-!
# Actual shock-or-fan classification of nonzero initial-jump boundaries

At almost every positive time either boundary of a nonzero original jump is
an edge of an actual nonempty ascending fan, moving at its original edge state,
or an actual downward jump moving at the mean of its two spatial traces.
Interactions are unrestricted. Equal-state material labels are excluded from
this active-wave statement. No physical S bound or CFL conclusion is assumed.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal

namespace NumStability

private theorem unique_minimizer_eq_label {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time label : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hbracket : (∃ y ∈ burgersFiniteActionMinimizingFeet old origin width x time, y ≤ label) ∧
      (∃ z ∈ burgersFiniteActionMinimizingFeet old origin width x time, label ≤ z))
    (heq : sInf (burgersFiniteActionMinimizingFeet old origin width x time) =
      burgersFiniteActionFoot old origin width x time) :
    sInf (burgersFiniteActionMinimizingFeet old origin width x time) = label ∧
      burgersFiniteActionFoot old origin width x time = label := by
  obtain ⟨⟨y, hy, hyl⟩, ⟨z, hz, hlz⟩⟩ := hbracket
  have hl := (burgersFiniteActionMinimizingFeet_sInf_isLeast
    old origin width x time hwidth htime).2 hy
  have hr := (burgersFiniteActionFoot_isGreatest
    old origin width x time hwidth htime).2 hz
  have hfoot : burgersFiniteActionFoot old origin width x time = label := by
    apply le_antisymm _ (hlz.trans hr)
    rw [← heq]
    exact hl.trans hyl
  exact ⟨heq.trans hfoot, hfoot⟩

private theorem left_unique_is_open_fan {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width time : ℝ) (j : Fin (N + 1))
    (hwidth : 0 < width) (htime : 0 < time)
    (hjump : burgersActionState old j.val ≠ burgersActionState old (j.val + 1))
    (heq : sInf (burgersFiniteActionMinimizingFeet old origin width
      (burgersFiniteActionLabelLeft old origin width
        (burgersActionFace origin width j.val) time) time) =
      burgersFiniteActionFoot old origin width
        (burgersFiniteActionLabelLeft old origin width
          (burgersActionFace origin width j.val) time) time) :
    burgersFiniteActionLabelLeft old origin width
        (burgersActionFace origin width j.val) time <
      burgersFiniteActionLabelRight old origin width
        (burgersActionFace origin width j.val) time ∧
    burgersActionState old j.val < burgersActionState old (j.val + 1) ∧
    burgersFiniteActionLabelLeft old origin width
        (burgersActionFace origin width j.val) time =
      burgersActionFace origin width j.val + burgersActionState old j.val * time := by
  let a := burgersActionFace origin width j.val
  have hf := unique_minimizer_eq_label old origin width _ time a hwidth.le htime
    (burgersFiniteActionLabelLeft_minimizers_bracket old origin width a time hwidth.le htime) heq
  have hpos := burgersFiniteActionLabelLeft_eq_characteristic_of_leastFoot_eq_face
    old origin width time j hwidth htime hf.1
  have hopen : burgersFiniteActionLabelLeft old origin width a time <
      burgersFiniteActionLabelRight old origin width a time := by
    apply lt_of_le_of_ne (burgersFiniteActionLabelBoundaries_ordered old origin width a time hwidth.le htime)
    intro hsame
    have hfr : burgersFiniteActionFoot old origin width
        (burgersFiniteActionLabelRight old origin width a time) time = a := by
      rw [← hsame]
      exact hf.2
    have hright := burgersFiniteActionLabelRight_eq_characteristic_of_greatestFoot_eq_face
      old origin width time j hwidth htime hfr
    have hm : (burgersActionState old j.val -
        burgersActionState old (j.val + 1)) * time = 0 := by
      dsimp [a] at hsame
      nlinarith [hpos, hright]
    exact hjump (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right htime.ne'))
  exact ⟨hopen, burgersFiniteActionLabelPlateau_face_ascending old origin width time j hwidth htime hopen, hpos⟩

private theorem right_unique_is_open_fan {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width time : ℝ) (j : Fin (N + 1))
    (hwidth : 0 < width) (htime : 0 < time)
    (hjump : burgersActionState old j.val ≠ burgersActionState old (j.val + 1))
    (heq : sInf (burgersFiniteActionMinimizingFeet old origin width
      (burgersFiniteActionLabelRight old origin width
        (burgersActionFace origin width j.val) time) time) =
      burgersFiniteActionFoot old origin width
        (burgersFiniteActionLabelRight old origin width
          (burgersActionFace origin width j.val) time) time) :
    burgersFiniteActionLabelLeft old origin width
        (burgersActionFace origin width j.val) time <
      burgersFiniteActionLabelRight old origin width
        (burgersActionFace origin width j.val) time ∧
    burgersActionState old j.val < burgersActionState old (j.val + 1) ∧
    burgersFiniteActionLabelRight old origin width
        (burgersActionFace origin width j.val) time =
      burgersActionFace origin width j.val + burgersActionState old (j.val + 1) * time := by
  let a := burgersActionFace origin width j.val
  have hf := unique_minimizer_eq_label old origin width _ time a hwidth.le htime
    (burgersFiniteActionLabelRight_minimizers_bracket old origin width a time hwidth.le htime) heq
  have hpos := burgersFiniteActionLabelRight_eq_characteristic_of_greatestFoot_eq_face
    old origin width time j hwidth htime hf.2
  have hopen : burgersFiniteActionLabelLeft old origin width a time <
      burgersFiniteActionLabelRight old origin width a time := by
    apply lt_of_le_of_ne (burgersFiniteActionLabelBoundaries_ordered old origin width a time hwidth.le htime)
    intro hsame
    have hfl : sInf (burgersFiniteActionMinimizingFeet old origin width
        (burgersFiniteActionLabelLeft old origin width a time) time) = a := by
      rw [hsame]
      exact hf.1
    have hleft := burgersFiniteActionLabelLeft_eq_characteristic_of_leastFoot_eq_face
      old origin width time j hwidth htime hfl
    have hm : (burgersActionState old j.val -
        burgersActionState old (j.val + 1)) * time = 0 := by
      dsimp [a] at hsame
      nlinarith [hpos, hleft]
    exact hjump (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right htime.ne'))
  exact ⟨hopen, burgersFiniteActionLabelPlateau_face_ascending old origin width time j hwidth htime hopen, hpos⟩

private theorem curve_cases_ae {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width : ℝ) (curve : ℝ → ℝ)
    {C : ℝ≥0} (hcurve : LipschitzWith C curve) (hwidth : 0 ≤ width) (a q : ℝ)
    (hcontact : ∀ time, 0 < time → sInf (burgersFiniteActionMinimizingFeet old origin width
      (curve time) time) = burgersFiniteActionFoot old origin width (curve time) time →
      curve time = a + q * time) :
    ∀ᵐ time : ℝ, 0 < time →
      (curve time = a + q * time ∧ deriv curve time = q ∧
        sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time) =
          burgersFiniteActionFoot old origin width (curve time) time) ∨
      (burgersFiniteActionEvolution old origin width (curve time) time <
          (curve time - sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time)) / time ∧
        deriv curve time =
          (((curve time - sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time)) / time) +
            burgersFiniteActionEvolution old origin width (curve time) time) / 2) := by
  filter_upwards [burgersFiniteAction_curve_shock_speed_ae old origin width curve hcurve hwidth,
    lipschitz_deriv_eq_slope_ae_of_eq_affine curve hcurve a q] with time hshock hlinear
  intro ht
  have hleast := burgersFiniteActionMinimizingFeet_sInf_isLeast old origin width (curve time) time hwidth ht
  have hgreat := burgersFiniteActionFoot_isGreatest old origin width (curve time) time hwidth ht
  by_cases heq : sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time) =
      burgersFiniteActionFoot old origin width (curve time) time
  · exact Or.inl ⟨hcontact time ht heq, hlinear (hcontact time ht heq), heq⟩
  · have hlt := lt_of_le_of_ne (hleast.2 hgreat.1) heq
    have hjump : burgersFiniteActionEvolution old origin width (curve time) time <
        (curve time - sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time)) / time := by
      rw [burgersFiniteActionEvolution_positive old origin width _ time ht,
        burgersFiniteActionVelocity]
      exact div_lt_div_of_pos_right (by linarith) ht
    have hs := hshock ht _ hleast.1 _ hgreat.1 heq
    refine Or.inr ⟨hjump, ?_⟩
    simpa only [burgersFiniteActionEvolution_positive old origin width _ time ht,
      burgersFiniteActionVelocity] using hs

/-- Every nonzero original-jump LEFT boundary is an actual open fan edge
or an actual shock, with its corresponding physical velocity almost everywhere. -/
theorem burgersFiniteActionLabelLeft_wave_classification_ae {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width : ℝ) (j : Fin (N + 1)) (hwidth : 0 < width)
    (hjump : burgersActionState old j.val ≠ burgersActionState old (j.val + 1)) :
    let a := burgersActionFace origin width j.val
    let curve := burgersFiniteActionLabelLeft old origin width a
    ∀ᵐ time : ℝ, 0 < time →
      (curve time < burgersFiniteActionLabelRight old origin width a time ∧
        burgersActionState old j.val < burgersActionState old (j.val + 1) ∧
        curve time = a + burgersActionState old j.val * time ∧
        deriv curve time = burgersActionState old j.val) ∨
      (burgersFiniteActionEvolution old origin width (curve time) time <
          (curve time - sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time)) / time ∧
        deriv curve time =
          (((curve time - sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time)) / time) +
            burgersFiniteActionEvolution old origin width (curve time) time) / 2) := by
  let a := burgersActionFace origin width j.val
  let curve := burgersFiniteActionLabelLeft old origin width a
  have hlip := (burgersFiniteActionLabelBoundaries_time_lipschitz old origin width a hwidth.le).1
  have hc := curve_cases_ae old origin width curve hlip hwidth.le a (burgersActionState old j.val)
    (fun t ht heq => (left_unique_is_open_fan old origin width t j hwidth ht hjump heq).2.2)
  filter_upwards [hc] with time ht
  intro htime
  rcases ht htime with ⟨hpos, hv, heq⟩ | hs
  · have hf := left_unique_is_open_fan old origin width time j hwidth htime hjump heq
    exact Or.inl ⟨hf.1, hf.2.1, hpos, hv⟩
  · exact Or.inr hs

/-- The corresponding RIGHT-boundary classification uses the original
right fan state; the shock branch uses the actual current physical traces. -/
theorem burgersFiniteActionLabelRight_wave_classification_ae {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width : ℝ) (j : Fin (N + 1)) (hwidth : 0 < width)
    (hjump : burgersActionState old j.val ≠ burgersActionState old (j.val + 1)) :
    let a := burgersActionFace origin width j.val
    let curve := burgersFiniteActionLabelRight old origin width a
    ∀ᵐ time : ℝ, 0 < time →
      (burgersFiniteActionLabelLeft old origin width a time < curve time ∧
        burgersActionState old j.val < burgersActionState old (j.val + 1) ∧
        curve time = a + burgersActionState old (j.val + 1) * time ∧
        deriv curve time = burgersActionState old (j.val + 1)) ∨
      (burgersFiniteActionEvolution old origin width (curve time) time <
          (curve time - sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time)) / time ∧
        deriv curve time =
          (((curve time - sInf (burgersFiniteActionMinimizingFeet old origin width (curve time) time)) / time) +
            burgersFiniteActionEvolution old origin width (curve time) time) / 2) := by
  let a := burgersActionFace origin width j.val
  let curve := burgersFiniteActionLabelRight old origin width a
  have hlip := (burgersFiniteActionLabelBoundaries_time_lipschitz old origin width a hwidth.le).2
  have hc := curve_cases_ae old origin width curve hlip hwidth.le a (burgersActionState old (j.val + 1))
    (fun t ht heq => (right_unique_is_open_fan old origin width t j hwidth ht hjump heq).2.2)
  filter_upwards [hc] with time ht
  intro htime
  rcases ht htime with ⟨hpos, hv, heq⟩ | hs
  · have hf := right_unique_is_open_fan old origin width time j hwidth htime hjump heq
    exact Or.inl ⟨hf.1, hf.2.1, hpos, hv⟩
  · exact Or.inr hs

end NumStability
