import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereLinearFunctionals.Signature
import ComputationalMathematics.HDP.Metric.Sphere.LinearFunctional

/-!
# Proof of concentration of linear functionals on the sphere

The Lipschitz constant and the symmetry of linear functionals on the sphere,
combined with the general concentration of Lipschitz functions on the sphere of
radius `√n`.
-/
noncomputable section
namespace NumStability.HDP.Contract

/-- Linear functionals of a uniform point of the sphere of radius `√n` are sub-Gaussian
with ψ₂ norm at most `C ‖θ‖`, in every positive dimension and for every `θ`, including
`n = 1` and `θ = 0`. -/
theorem sphere_linear_functionals : sphereLinearFunctionalsStatement :=
  NumStability.HDP.Metric.Sphere.LinearFunctional.linear_functional_concentration

end NumStability.HDP.Contract
