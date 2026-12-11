import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Action
import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Concentration on the Grassmannian

In projection-matrix coordinates, with the operator-norm distance and the unique
orthogonally invariant law on `G(n,k)`: there is one absolute constant `C > 0` such that for
every `n ≥ 1`, every `k ≤ n`, every random subspace `X` with this law and every Lipschitz
`f : G(n,k) → ℝ`, `f(X)` is integrable and, with `Z = f(X) - E f(X)` and
`b = C ‖f‖_Lip / √n`, `Z` is measurable, `Z = 0` almost surely if `b = 0`, and
`E exp(Z²/b²) ≤ 2` if `b > 0`. Here `‖f‖_Lip` is the optimal nonnegative Lipschitz constant.
-/

noncomputable section
universe u
open MeasureTheory

namespace NumStability.HDP.Contract.GrassmannianConcentration

open NumStability.HDP.Geometry.Grassmannian.Coordinates
open NumStability.LebesgueExpectation

/-- Square-exponential concentration on `G(n,k)` for all ranks `k ≤ n` and every random
subspace with the invariant law, with one absolute constant and the optimal Lipschitz
constant for the operator-norm distance. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (k : ℕ) (hk : k ≤ n),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Grassmannian n k), Measurable X →
      Measure.map X P = Canonical.law n k hk →
      ∀ f : Grassmannian n k → ℝ, (Admissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (X ω)
        let Z : Ω → ℝ := fun ω => Y ω - expectation P Y
        let b : ℝ := C * sInf (Admissible f) / Real.sqrt n
        Integrable Y P ∧ Measurable Z ∧
          (b = 0 → Z =ᵐ[P] (fun _ => 0)) ∧
          (0 < b →
            Integrable (fun ω => Real.exp (Z ω ^ 2 / b ^ 2)) P ∧
            (∫ ω, Real.exp (Z ω ^ 2 / b ^ 2) ∂P) ≤ 2)

end NumStability.HDP.Contract.GrassmannianConcentration
