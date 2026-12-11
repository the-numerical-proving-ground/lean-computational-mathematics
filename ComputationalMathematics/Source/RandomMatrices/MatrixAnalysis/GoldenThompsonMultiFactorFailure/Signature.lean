import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.Zip
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Failure of the Golden–Thompson inequality for three or more factors

For every `k ≥ 3` there are a dimension `n` and an ordered list of `k` real symmetric `n × n`
matrices `X₁, …, Xₖ` such that the spectral exponentials of the `Xᵢ` and of their sum exist and
every choice of them satisfies `tr (e^{X₁} ⋯ e^{Xₖ}) < tr e^{X₁ + ⋯ + Xₖ}`. Hence the bound
`tr e^{X₁ + ⋯ + Xₖ} ≤ tr (e^{X₁} ⋯ e^{Xₖ})` fails for every number of factors at least three.
The dimension is quantified existentially; no particular value is fixed.
-/

namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- For each `k ≥ 3`, some finite dimension carries `k` real symmetric matrices for which the
trace of the product of their exponentials is strictly smaller than the trace of the
exponential of their sum. -/
def goldenThompsonMultiFactorFailureStatement : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ n : ℕ, ∃ xs : List (RealMatrix n),
      xs.length = k ∧ (∀ X ∈ xs, RawSymmetric X) ∧
      (∃ ys : List (RealMatrix n), ∃ ES : RealMatrix n,
        xs.length = ys.length ∧
          (∀ p ∈ xs.zip ys, RawSpectralImage p.1 Real.exp p.2) ∧
          RawSpectralImage xs.sum Real.exp ES) ∧
      (∀ (ys : List (RealMatrix n)) (ES : RealMatrix n),
        xs.length = ys.length →
        (∀ p ∈ xs.zip ys, RawSpectralImage p.1 Real.exp p.2) →
        RawSpectralImage xs.sum Real.exp ES → Matrix.trace ys.prod < Matrix.trace ES)

end NumStability.HDP.Contract
