import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Genuine Hilbert weak-ball compactness through the Riesz map

The original real Hilbert norm is retained. Its actual Riesz isometry identifies
vectors with the genuine weak dual; Banach--Alaoglu then gives compact norm balls
in these weak coordinates. Weakly closed norm sublevels prove lower
semicontinuity and preserve eventual norm bounds at weak limits. Compactness
gives cluster points for arbitrary filters, without sequential compactness or
separability assumptions. The existing completed Riemannian energy Hilbert space
is an instance of this original-norm Hilbert setting; no completed-form normal
contraction, image identification or pointwise Markov property is assumed here.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology

namespace NumStability.Analysis.InnerProductSpace.HilbertWeakCompactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Actual Riesz representation, with the genuine weak-dual topology on the codomain. -/
def weakRiesz (v : H) : WeakDual ℝ H :=
  StrongDual.toWeakDual (_root_.InnerProductSpace.toDual ℝ H v)

/-- The original Hilbert vector represented by a weak-dual point. -/
def weakVector (w : WeakDual ℝ H) : H :=
  (_root_.InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w)

private theorem weakVector_weakRiesz (v : H) : weakVector (weakRiesz v) = v := by
  change (_root_.InnerProductSpace.toDual ℝ H).symm
    (_root_.InnerProductSpace.toDual ℝ H v) = v
  exact (_root_.InnerProductSpace.toDual ℝ H).symm_apply_apply v

private theorem weakRiesz_weakVector (w : WeakDual ℝ H) : weakRiesz (weakVector w) = w := by
  change StrongDual.toWeakDual
    ((_root_.InnerProductSpace.toDual ℝ H)
      ((_root_.InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w))) = w
  rw [(_root_.InnerProductSpace.toDual ℝ H).apply_symm_apply]
  rfl

private theorem norm_weakVector (w : WeakDual ℝ H) :
    ‖weakVector w‖ = ‖WeakDual.toStrongDual w‖ :=
  (_root_.InnerProductSpace.toDual ℝ H).symm.norm_map (WeakDual.toStrongDual w)

private theorem norm_sublevel_eq_dual_ball (r : ℝ) :
    (fun w : WeakDual ℝ H => ‖weakVector w‖) ⁻¹' Iic r =
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) r := by
  ext w
  simp only [mem_preimage, mem_Iic, mem_closedBall, dist_zero_right, norm_weakVector]

/-- Strong Hilbert convergence implies convergence in the actual weak coordinates. -/
theorem continuous_weakRiesz : Continuous (weakRiesz : H → WeakDual ℝ H) :=
  NormedSpace.Dual.toWeakDual_continuous.comp
    (_root_.InnerProductSpace.toDual ℝ H).continuous

/-- Banach--Alaoglu applied to the actual Riesz dual ball, including a trivial Hilbert space. -/
theorem isCompact_norm_sublevel (r : ℝ) :
    IsCompact {w : WeakDual ℝ H | ‖weakVector w‖ ≤ r} := by
  change IsCompact ((fun w : WeakDual ℝ H => ‖weakVector w‖) ⁻¹' Iic r)
  rw [norm_sublevel_eq_dual_ball]
  exact WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := H) (0 : StrongDual ℝ H) r

/-- Weak lower semicontinuity of the original Hilbert norm, proved by its actual closed balls. -/
theorem lowerSemicontinuous_norm_weakVector :
    LowerSemicontinuous (fun w : WeakDual ℝ H => ‖weakVector w‖) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  rw [norm_sublevel_eq_dual_ball]
  exact WeakDual.isClosed_closedBall (0 : StrongDual ℝ H) r

/-- Every eventually norm-bounded net has a weak cluster vector in the same norm ball.
No countability or separability premise is used. -/
theorem exists_weakCluster_mem_ball {α : Type*} (F : Filter α) [NeBot F]
    (u : α → H) (r : ℝ) (hbounded : ∀ᶠ a in F, ‖u a‖ ≤ r) :
    ∃ v : H, ‖v‖ ≤ r ∧ MapClusterPt (weakRiesz v) F (fun a => weakRiesz (u a)) := by
  have hev : ∀ᶠ a in F, weakRiesz (u a) ∈ {w : WeakDual ℝ H | ‖weakVector w‖ ≤ r} := by
    filter_upwards [hbounded] with a ha
    simpa only [mem_ofPred_eq, weakVector_weakRiesz] using ha
  have hmap : Filter.map (fun a => weakRiesz (u a)) F ≤
      𝓟 {w : WeakDual ℝ H | ‖weakVector w‖ ≤ r} :=
    Filter.le_principal_iff.mpr hev
  obtain ⟨w, hw, hcluster⟩ := (isCompact_norm_sublevel (H := H) r).exists_mapClusterPt hmap
  refine ⟨weakVector w, hw, ?_⟩
  simpa only [weakRiesz_weakVector] using hcluster

/-- A genuine weak limit inherits every eventual original-norm bound. -/
theorem norm_le_of_weakRiesz_tendsto {α : Type*} (F : Filter α) [NeBot F]
    (u : α → H) (v : H) (r : ℝ)
    (hweak : Tendsto (fun a => weakRiesz (u a)) F (𝓝 (weakRiesz v)))
    (hbounded : ∀ᶠ a in F, ‖u a‖ ≤ r) : ‖v‖ ≤ r := by
  have hev : ∀ᶠ a in F,
      weakRiesz (u a) ∈ (fun w : WeakDual ℝ H => ‖weakVector w‖) ⁻¹' Iic r := by
    filter_upwards [hbounded] with a ha
    simpa only [mem_preimage, mem_Iic, weakVector_weakRiesz] using ha
  have hm := (lowerSemicontinuous_norm_weakVector (H := H)).isClosed_preimage r
  have hv := hm.mem_of_tendsto hweak hev
  simpa only [mem_preimage, mem_Iic, weakVector_weakRiesz] using hv

end NumStability.Analysis.InnerProductSpace.HilbertWeakCompactness
