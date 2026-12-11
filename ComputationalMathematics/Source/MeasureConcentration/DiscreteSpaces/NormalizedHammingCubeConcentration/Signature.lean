import ComputationalMathematics.HDP.Metric.Hamming.Basic
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Probability.HasLaw

/-!
# Centered ψ₂ bound on the normalized Hamming cube

There is an absolute constant `C > 0` such that for every `n ≥ 1`, every random
point `X` with the uniform law on `{0,1}ⁿ` (on any probability space) and every
function `f : {0,1}ⁿ → ℝ`, the variable `f(X)` is integrable and
`‖f(X) - E f(X)‖_ψ₂ ≤ C ‖f‖_Lip / √n`, where `‖f‖_Lip` is the infimum of the
Lipschitz constants of `f` for the normalized Hamming distance. The statement
coincides with `hammingCubeConcentrationStatement`.
-/

noncomputable section
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming
open NumStability.HDP.Scalar.SubGaussian

/-- Centered ψ₂ concentration of every function of a uniform point of the
normalized Hamming cube, with rate `‖f‖_Lip / √n` and one absolute constant. -/
def normalizedHammingCubeConcentrationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → BinaryWord n),
      Measurable X → HasLaw X (cubeUniformLaw n) P →
        ∀ f : BinaryWord n → ℝ,
          Integrable (fun ω => f (X ω)) P ∧
            PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
              ENNReal.ofReal (C * sInf (realLipschitzConstants f) / Real.sqrt (n : ℝ))

end NumStability.HDP.Contract
