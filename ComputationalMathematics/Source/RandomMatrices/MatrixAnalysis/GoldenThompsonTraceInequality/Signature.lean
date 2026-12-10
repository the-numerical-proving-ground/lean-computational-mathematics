import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Golden–Thompson trace inequality: statement

For arbitrary real symmetric matrices, the exponential of their sum has trace
at most the trace of the ordinary product of their exponentials. All three
spectral images exist, and every valid triple satisfies the inequality.
Commutation and positivity of the inputs are not hypotheses. The empty-matrix
case is included.
-/

namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- The two-matrix trace inequality for all valid spectral exponential images. -/
def goldenThompsonTraceInequalityStatement : Prop :=
  ∀ (n : ℕ) (A B : RealMatrix n), RawSymmetric A → RawSymmetric B →
    (∃ EA EB EAB : RealMatrix n,
      RawSpectralImage A Real.exp EA ∧ RawSpectralImage B Real.exp EB ∧
        RawSpectralImage (A+B) Real.exp EAB) ∧
    (∀ EA EB EAB : RealMatrix n, RawSpectralImage A Real.exp EA →
      RawSpectralImage B Real.exp EB → RawSpectralImage (A+B) Real.exp EAB →
        Matrix.trace EAB ≤ Matrix.trace (EA*EB))
end NumStability.HDP.Contract
