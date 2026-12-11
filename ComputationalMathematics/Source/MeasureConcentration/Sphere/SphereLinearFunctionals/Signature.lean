import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.Concentration

/-!
# Linear functionals of a uniform point on the sphere

There is an absolute constant `C > 0` such that for every `n ≥ 1`, every random point
`X` with the uniform law on the sphere of radius `√n` in `ℝⁿ` and every `θ ∈ ℝⁿ`, the
variable `Y = ⟨X, θ⟩` is integrable, has mean zero and is sub-Gaussian. The optimal
Lipschitz constant of `x ↦ ⟨x, θ⟩` on the sphere is `‖θ‖`, centering does not change
the ψ₂ norm of `Y`, and `‖Y‖_ψ₂ ≤ C ‖θ‖`. Dimension one and `θ = 0` are included.
-/
noncomputable section
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Concentration
open NumStability.HDP.Scalar.SubGaussian

/-- Sub-Gaussian concentration of the linear functionals `x ↦ ⟨x, θ⟩` of a uniform
point of the sphere of radius `√n`, with mean zero, optimal Lipschitz constant `‖θ‖`
and one absolute constant. -/
def sphereLinearFunctionalsStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
    Measurable X → HasLaw X (sqrtDimensionArea n hn) μ →
    ∀ θ : Euclidean n,
      let f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ := fun x => inner ℝ x.val θ
      let Y : Ω → ℝ := fun ω => f (X ω)
      Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = 0 ∧
      IsSubGaussian μ Y ∧
      (realLipschitzConstants f).Nonempty ∧
      sInf (realLipschitzConstants f) = ‖θ‖ ∧
      PsiTwoNorm μ (fun ω => Y ω - ∫ z, Y z ∂μ) = PsiTwoNorm μ Y ∧
      PsiTwoNorm μ Y ≤ ENNReal.ofReal (C * ‖θ‖) ∧
      PsiTwoNorm μ (fun ω => Y ω - ∫ z, Y z ∂μ) ≤
        ENNReal.ofReal (C * sInf (realLipschitzConstants f))

end NumStability.HDP.Contract
