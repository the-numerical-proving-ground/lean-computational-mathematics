import ComputationalMathematics.HDP.Metric.Permutation.Lipschitz
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Probability.HasLaw

/-!
# Concentration on the symmetric group

There is an absolute constant `C > 0` such that for every `n ≥ 1`, every random
permutation `X` of `Fin n` with the uniform law (on any probability space) and every
real function `f` on permutations, `f(X)` is integrable and
`‖f(X) - E f(X)‖_ψ₂ ≤ C L / √n`. Here `L` is the infimum of the nonnegative Lipschitz
constants of `f` for the normalized Hamming distance on permutations. The case
`n = 1`, where the group has a single element, is included.
-/

noncomputable section
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory Equiv
open NumStability.HDP.Metric.Permutation
open NumStability.HDP.Scalar.SubGaussian

/-- Centered ψ₂ concentration of every function of a uniform random permutation,
with rate `L / √n` for the optimal nonnegative Lipschitz constant `L` and one absolute
constant. -/
def symmetricGroupConcentrationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Perm (Fin n)),
      Measurable X → HasLaw X (uniformLaw n) P →
        ∀ f : Perm (Fin n) → ℝ,
          Integrable (fun ω => f (X ω)) P ∧
            PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
              ENNReal.ofReal (C * sInf (nonnegativeLipschitzConstants f) /
                Real.sqrt (n : ℝ))

end NumStability.HDP.Contract
