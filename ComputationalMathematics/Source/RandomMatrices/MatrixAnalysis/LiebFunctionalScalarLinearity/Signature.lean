import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The one-dimensional case of Lieb's trace function

For each real `h`, the function `x ↦ exp (h + log x)` agrees on `x > 0` with the real linear map
`x ↦ e^h x`, and it is concave on `(0, ∞)`. The linear map is defined on all of `ℝ`, but the
agreement is asserted only on the positive half-line: `Real.log` is extended to `x ≤ 0` by
`log 0 = 0` and `log x = log |x|`, so the composite is not linear on all of `ℝ`.
-/
noncomputable section
namespace NumStability.HDP.Contract

/-- For each `h`, the function `x ↦ exp (h + log x)` is the restriction to `x > 0` of the linear
map `x ↦ e^h x`, and it is concave on `(0, ∞)`. -/
def liebFunctionalScalarLinearityStatement : Prop :=
  ∀ h : ℝ, ∃ T : ℝ →ₗ[ℝ] ℝ,
    (∀ x : ℝ, T x = Real.exp h * x) ∧
    (∀ x : ℝ, 0 < x → Real.exp (h + Real.log x) = T x) ∧
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => Real.exp (h + Real.log x))

end NumStability.HDP.Contract
