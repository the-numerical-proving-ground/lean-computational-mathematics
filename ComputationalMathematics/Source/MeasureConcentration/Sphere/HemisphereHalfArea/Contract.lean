import ComputationalMathematics.Source.MeasureConcentration.Sphere.HemisphereHalfArea.Signature
import ComputationalMathematics.HDP.Metric.Sphere.HemisphereComparison

/-!
# Proof that a hemisphere has half the area

The first-coordinate half-mass result on spheres of arbitrary positive radius,
applied at radius `√n`. Dimension one is included.
-/
noncomputable section
namespace NumStability.HDP.Contract.HemisphereHalfArea
open NumStability.HDP.Metric.Sphere

theorem contract : hemisphereHalfAreaStatement := by
  intro n hn
  exact HemisphereComparison.radius_first_coordinate_half_mass n hn (Real.sqrt n)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

end NumStability.HDP.Contract.HemisphereHalfArea
