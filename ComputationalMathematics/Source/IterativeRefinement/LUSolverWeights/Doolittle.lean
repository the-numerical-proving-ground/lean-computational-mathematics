--
-- The literal -> handoff for.

import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.DoolittleResiduals
import ComputationalMathematics.Source.IterativeRefinement.Solve.Results.Theorems

namespace NumStability

open scoped BigOperators

/-! All source references are to, *
(SIAM, 2002), and,
-/

/-- the concrete solver weight associated with the
rounded Doolittle factors:

`W = 3n / (1 - 3nu) * |L_hat| |U_hat|`.

Writing the coefficient without division by `u` keeps the definition valid
also for an exact model with `u = 0`. -/
noncomputable def rectRoundedLoopW {n : ℕ}
    (fp : FPModel) (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j =>
    (((3 * n : ℕ) : ℝ) /
        (1 - ((3 * n : ℕ) : ℝ) * fp.u)) *
      ∑ k : Fin n,
        |rectRoundedLoopL fp (Nat.le_refl n) A i k| *
          |rectRoundedLoopU fp (Nat.le_refl n) A k j|

/-- literally: multiplying the concrete weight by the
unit roundoff gives the `gamma_(3n) |L_hat| |U_hat|` envelope produced by
-/
theorem u_mul_rectRoundedLoopW_eq {n : ℕ}
    (fp : FPModel) (A : Fin n → Fin n → ℝ)
    (hn3 : gammaValid fp (3 * n)) (i j : Fin n) :
    fp.u * rectRoundedLoopW fp A i j =
      gamma fp (3 * n) *
        ∑ k : Fin n,
          |rectRoundedLoopL fp (Nat.le_refl n) A i k| *
            |rectRoundedLoopU fp (Nat.le_refl n) A k j| := by
  have hden : 1 - ((3 * n : ℕ) : ℝ) * fp.u ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr hn3
  simp only [rectRoundedLoopW, gamma]
  field_simp [hden]

/--

Run the literal rounded square Doolittle loop, followed by the repository's
actual rounded forward and backward substitutions. constructs
the perturbation for that computed solution; above rewrites
its envelope as `u W`. Hence the actual solver satisfies 's
`SolverWBound` with the displayed concrete `W`.

No residual, execution, backward-error, or solver-bound conclusion is a
hypothesis of this endpoint. -/
theorem rectRoundedLoop_lu_solve_SolverWBound_source
    {n : ℕ} (fp : FPModel) (A : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ)
    (hU_diag : ∀ k : Fin n,
      rectRoundedLoopU fp (Nat.le_refl n) A k k ≠ 0)
    (hn : gammaValid fp n)
    (hn3 : gammaValid fp (3 * n)) :
    let L_hat := rectRoundedLoopL fp (Nat.le_refl n) A
    let U_hat := rectRoundedLoopU fp (Nat.le_refl n) A
    let y_hat := fl_forwardSub fp n L_hat b
    let x_hat := fl_backSub fp n U_hat y_hat
    SolverWBound n A
      (rectRoundedLoopW fp A) fp.u b x_hat := by
  dsimp only
  have hsource :=
    rectRoundedLoop_square_lu_solve_backward_error_source
      fp A b hU_diag hn hn3
  dsimp only at hsource
  obtain ⟨DeltaA, hDeltaA, hsolve⟩ := hsource
  refine ⟨DeltaA, ?_, hsolve⟩
  intro i j
  calc
    |DeltaA i j| ≤
        gamma fp (3 * n) *
          ∑ k : Fin n,
            |rectRoundedLoopL fp (Nat.le_refl n) A i k| *
              |rectRoundedLoopU fp (Nat.le_refl n) A k j| :=
      hDeltaA i j
    _ = fp.u * rectRoundedLoopW fp A i j :=
      (u_mul_rectRoundedLoopW_eq fp A hn3 i j).symm

end NumStability
