import ComputationalMathematics.Analysis.InnerProductSpace.HilbertWeakCompactness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Linarith

/-!
# Weak energy limits with strongly convergent inclusion images

All Hilbert norms and the bounded linear inclusion are the original ones.
Actual Riesz evaluation and genuine adjoint duality identify the inclusion
image of a weak limit (or weak cluster vector) with a strongly convergent
image limit. A supporting inner-product inequality gives lower
semicontinuity of the difference of squared norms along this weak/strong
convergence. This does not subtract independent lower bounds. Genuine weak
ball compactness then constructs a vector with the specified image and
energy bound. Arbitrary filters, trivial Hilbert spaces and no separability
assumption are retained. Completed positive-part closure and the Markov law
still require actual approximation data; neither is supplied as a profile.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace NumStability.Analysis.InnerProductSpace.HilbertWeakEnergyClosure

open HilbertWeakCompactness

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Genuine weak-dual evaluation gives convergence of each actual Hilbert pairing. -/
theorem tendsto_inner_of_weakRiesz {α : Type*} (F : Filter α) (u : α → H) (w z : H)
    (hweak : Tendsto (fun a => weakRiesz (u a)) F (𝓝 (weakRiesz w))) :
    Tendsto (fun a => inner ℝ (u a) z) F (𝓝 (inner ℝ w z)) := by
  have he : Continuous (fun q : WeakDual ℝ H => q z) := WeakBilin.eval_continuous _ z
  have ht := (he.tendsto (weakRiesz w)).comp hweak
  exact ht

/-- Actual adjoint duality identifies the inclusion image of a weak limit
whenever the SAME inclusion images converge strongly. -/
theorem image_eq_of_weak_strong_tendsto {α : Type*} (F : Filter α) [NeBot F]
    (I : H →L[ℝ] K) (u : α → H) (w : H) (v : K)
    (hweak : Tendsto (fun a => weakRiesz (u a)) F (𝓝 (weakRiesz w)))
    (hstrong : Tendsto (fun a => I (u a)) F (𝓝 v)) : I w = v := by
  apply ext_inner_right ℝ
  intro z
  have hw := tendsto_inner_of_weakRiesz F u w (I.adjoint z) hweak
  have hleft : Tendsto (fun a => inner ℝ (I (u a)) z) F (𝓝 (inner ℝ (I w) z)) := by
    simpa only [ContinuousLinearMap.adjoint_inner_right] using hw
  have hright : Tendsto (fun a => inner ℝ (I (u a)) z) F (𝓝 (inner ℝ v z)) :=
    hstrong.inner tendsto_const_nhds
  exact tendsto_nhds_unique hleft hright

/-- A genuine weak cluster vector has the same uniquely determined strong image limit.
The refinement is an actual ultrafilter, with no subsequence assertion. -/
theorem image_eq_of_weakCluster_strong_tendsto {α : Type*} (F : Filter α)
    (I : H →L[ℝ] K) (u : α → H) (w : H) (v : K)
    (hcluster : MapClusterPt (weakRiesz w) F (fun a => weakRiesz (u a)))
    (hstrong : Tendsto (fun a => I (u a)) F (𝓝 v)) : I w = v := by
  obtain ⟨U, hUF, hUw⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  exact image_eq_of_weak_strong_tendsto (U : Filter α) I u w v hUw
    (hstrong.mono_left hUF)

omit [CompleteSpace K] in
/-- The supporting pairing bound and STRONG image convergence prove the
actual difference-of-squares bound at a weak limit. -/
theorem energy_le_of_weak_strong_tendsto {α : Type*} (F : Filter α) [NeBot F]
    (I : H →L[ℝ] K) (u : α → H) (w : H) (v : K) (C : ℝ)
    (hweak : Tendsto (fun a => weakRiesz (u a)) F (𝓝 (weakRiesz w)))
    (hstrong : Tendsto (fun a => I (u a)) F (𝓝 v))
    (henergy : ∀ᶠ a in F, ‖u a‖ ^ 2 - ‖I (u a)‖ ^ 2 ≤ C) :
    ‖w‖ ^ 2 - ‖v‖ ^ 2 ≤ C := by
  have hinner := tendsto_inner_of_weakRiesz F u w w hweak
  have hnorm : Tendsto (fun a => ‖I (u a)‖ ^ 2) F (𝓝 (‖v‖ ^ 2)) :=
    hstrong.norm.pow 2
  have hlim : Tendsto (fun a => 2 * inner ℝ (u a) w - ‖w‖ ^ 2 - ‖I (u a)‖ ^ 2) F
      (𝓝 (2 * inner ℝ w w - ‖w‖ ^ 2 - ‖v‖ ^ 2)) :=
    ((tendsto_const_nhds.mul hinner).sub tendsto_const_nhds).sub hnorm
  have hsupport : ∀ᶠ a in F,
      2 * inner ℝ (u a) w - ‖w‖ ^ 2 - ‖I (u a)‖ ^ 2 ≤ C := by
    filter_upwards [henergy] with a ha
    have hsq := sq_nonneg ‖u a - w‖
    rw [norm_sub_sq_real] at hsq
    linarith only [hsq, ha]
  have h := le_of_tendsto hlim hsupport
  rw [real_inner_self_eq_norm_sq] at h
  linarith only [h]

/-- Genuine weak compactness constructs an actual energy vector above a strong image
limit, retaining the separate difference-of-squares bound from the approximants. -/
theorem exists_image_energy_le_of_bounded_approximation {α : Type*}
    (F : Filter α) [NeBot F] (I : H →L[ℝ] K) (u : α → H) (v : K) (R C : ℝ)
    (hbounded : ∀ᶠ a in F, ‖u a‖ ≤ R)
    (hstrong : Tendsto (fun a => I (u a)) F (𝓝 v))
    (henergy : ∀ᶠ a in F, ‖u a‖ ^ 2 - ‖I (u a)‖ ^ 2 ≤ C) :
    ∃ w : H, ‖w‖ ≤ R ∧ I w = v ∧ ‖w‖ ^ 2 - ‖I w‖ ^ 2 ≤ C := by
  obtain ⟨w, hw, hcluster⟩ := exists_weakCluster_mem_ball F u R hbounded
  obtain ⟨U, hUF, hUw⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hstrongU := hstrong.mono_left hUF
  have himage := image_eq_of_weak_strong_tendsto (U : Filter α) I u w v hUw hstrongU
  have he := energy_le_of_weak_strong_tendsto (U : Filter α) I u w v C hUw hstrongU
    (henergy.filter_mono hUF)
  refine ⟨w, hw, himage, ?_⟩
  simpa only [himage] using he

end NumStability.Analysis.InnerProductSpace.HilbertWeakEnergyClosure
