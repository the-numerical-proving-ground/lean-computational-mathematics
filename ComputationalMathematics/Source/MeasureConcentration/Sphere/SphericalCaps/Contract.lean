import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphericalCaps.Signature
import ComputationalMathematics.HDP.Metric.Sphere.CapFamilies

/-!
# Proof that spherical caps are linear sublevel sets

Caps of negative radius, of radius zero and of radius at least twice the sphere
radius are handled directly. The equality of the family of caps with the family of
linear sublevel sets is the general result `complete_cap_families_equal`, valid on
spheres of every positive radius, in particular `1` and `√n`.
-/

noncomputable section

namespace NumStability.HDP.Contract.SphericalCaps

/-- Caps and linear sublevel sets coincide on the spheres of radius `1` and `√n`,
with the empty, singleton and whole-sphere cases. -/
theorem contract : Statement := by
  intro n hn R hR
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hRpos : 0 < R := by
    rcases hR with rfl | rfl
    · norm_num
    · exact Real.sqrt_pos.mpr (by exact_mod_cast hnpos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a r hr
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact not_le_of_gt hr (dist_nonneg.trans hx)
  · intro a
    simp [closedCap]
  · intro a r hr
    exact NumStability.HDP.Metric.Sphere.CapFamilies.metric_cap_full a hr
  · simpa only [closedCap, linearSublevel,
      NumStability.HDP.Metric.Sphere.CapComparison.lowerCap] using
      NumStability.HDP.Metric.Sphere.CapFamilies.complete_cap_families_equal n hnpos R hRpos

end NumStability.HDP.Contract.SphericalCaps
