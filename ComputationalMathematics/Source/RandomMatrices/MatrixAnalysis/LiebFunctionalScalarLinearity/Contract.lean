import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.LiebFunctionalScalarLinearity.Signature

/-!
# The one-dimensional case of Lieb's trace function: proof

For each real `h` and `x > 0`, `exp (h + log x) = e^h x`, so the function agrees on the positive
half-line with multiplication by `e^h`. Concavity there follows from linearity of that map.
-/
noncomputable section
namespace NumStability.HDP.Contract

/-- The function `x ↦ exp (h + log x)` is the restriction of a real linear map to `(0, ∞)`, and
hence concave there. -/
theorem lieb_functional_scalar_linearity : liebFunctionalScalarLinearityStatement := by
  intro h
  let T : ℝ →ₗ[ℝ] ℝ := Real.exp h • LinearMap.id
  have hT (x : ℝ) : T x = Real.exp h * x := by
    rfl
  have hEq (x : ℝ) (hx : 0 < x) : Real.exp (h + Real.log x) = T x := by
    rw [hT, Real.exp_add, Real.exp_log hx]
  refine ⟨T, hT, hEq, ?_⟩
  exact (T.concaveOn (convex_Ioi (0 : ℝ))).congr fun x hx => (hEq x hx).symm

end NumStability.HDP.Contract
