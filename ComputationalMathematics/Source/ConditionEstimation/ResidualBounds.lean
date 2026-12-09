import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ComputedResidual
import ComputationalMathematics.Algorithms.CondEstimation

namespace NumStability

open scoped BigOperators

/-!
# > 15: practical-bound norm-estimation bridge

 begins with the observation that the right-hand side of the
practical forward-error bound has the form `|A⁻¹| d`, with `d ≥ 0`.
 then rewrites its infinity norm as the matrix norm of
`A⁻¹ diag(d)`. This file composes the actual computed-residual
quantity with that identity, so the combined handoff is explicit.
-/

/-- The computed-residual safety vector occurring in the relation is componentwise
nonnegative. -/
theorem computedResidualSafetyTerm_nonneg
    (fp : FPModel) (n : ℕ) (A : Fin n → Fin n → ℝ)
    (y b : Fin n → ℝ) (hn1 : gammaValid fp (n + 1)) :
    ∀ i, 0 ≤ ComputedResidualSafetyTerm fp n A y b i := by
  intro i
  unfold ComputedResidualSafetyTerm
  exact add_nonneg (abs_nonneg _)
    (mul_nonneg (gamma_nonneg fp hn1)
      (add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun j _ =>
          mul_nonneg (abs_nonneg _) (abs_nonneg _))))

/-- specialized to the concrete `d` produced:
`‖|A⁻¹|d‖∞ = ‖A⁻¹ diag(d)‖∞`. -/
theorem computedResidualSafetyTerm_cond_norm_identity
    (fp : FPModel) (n : ℕ) (hn : 0 < n)
    (A A_inv : Fin n → Fin n → ℝ) (y b : Fin n → ℝ)
    (hn1 : gammaValid fp (n + 1)) :
    infNormVec (ComputedResidualImage fp n A A_inv y b) =
      infNorm (fun i j =>
        A_inv i j * ComputedResidualSafetyTerm fp n A y b j) := by
  simpa [ComputedResidualImage] using!
    cond_norm_identity n hn A_inv
      (ComputedResidualSafetyTerm fp n A y b)
      (computedResidualSafetyTerm_nonneg fp n A y b hn1)

/-- The actual practical bound, with its numerator rewritten by the
 This is the implementation-facing analysis
7-to-15 bridge used by norm estimation. -/
theorem practical_bound_bridge
    (fp : FPModel) (n : ℕ) (hn : 0 < n)
    (A A_inv : Fin n → Fin n → ℝ) (x y b : Fin n → ℝ)
    (hInv : IsLeftInverse n A A_inv)
    (hAx : ∀ i, ∑ j : Fin n, A i j * x j = b i)
    (hγn : gammaValid fp n) (hγn1 : gammaValid fp (n + 1))
    (hy : 0 < infNormVec y) :
    infNormVec (fun i => x i - y i) / infNormVec y ≤
      infNorm (fun i j =>
        A_inv i j * ComputedResidualSafetyTerm fp n A y b j) /
        infNormVec y := by
  rw [← computedResidualSafetyTerm_cond_norm_identity fp n hn A A_inv y b hγn1]
  exact relative_infNorm_bound fp n A A_inv x y b
    hInv hAx hγn hγn1 hy

end NumStability
