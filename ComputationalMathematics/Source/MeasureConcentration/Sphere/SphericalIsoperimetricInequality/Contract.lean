import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphericalIsoperimetricInequality.Signature
import ComputationalMathematics.HDP.Metric.Sphere.OuterCapMinimizer
import ComputationalMathematics.HDP.Metric.Sphere.CapFamilies

/-!
# Proof of the isoperimetric inequality on the sphere

A lower cap `{x | x₁ ≤ h}` with the same outer area as `A` has neighborhoods of no
larger area at every positive radius, and is empty when the area is zero. Linear
sublevel sets of the sphere are closed metric caps, which gives the required cap.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Contract.SphericalIsoperimetricInequality
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.CapComparison

theorem contract : Statement := by
  intro n hn A
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  let p : Euclidean n := EuclideanSpace.single (⟨0, hpos⟩ : Fin n) 1
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (fun v : Euclidean n => v ⟨0, hpos⟩) h
    simp [p] at he
  obtain ⟨height, hzero, _, hmass, hcomp⟩ :=
    OuterCapMinimizer.unit_outer_cap_minimizer_with_endpoints n hpos p hp A
  obtain ⟨center, r, heq⟩ := CapFamilies.linear_sublevel_is_metric_cap n hpos 1 (by norm_num) p height
  have hcap : lowerCap n 1 p height = closedCap center r := heq
  refine ⟨center, r, ?_, ?_, ?_⟩
  · rw [← hcap]
    exact hmass
  · intro hz
    rw [← hcap, hzero hz]
    exact Isoperimetry.empty_lower_cap n p
  · intro epsilon he
    rw [← hcap]
    exact hcomp epsilon he

end NumStability.HDP.Contract.SphericalIsoperimetricInequality
