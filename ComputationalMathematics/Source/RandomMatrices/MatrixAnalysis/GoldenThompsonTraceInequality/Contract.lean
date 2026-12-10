import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.GoldenThompsonTraceInequality.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.GoldenThompson

/-!
# Golden–Thompson trace inequality

The reusable finite-dimensional trace inequality supplies both spectral-image
existence and the bound for every valid realization, for arbitrary real
symmetric inputs. Its proof uses unconditional Lieb concavity and finite
coordinate pinching.
-/

namespace NumStability.HDP.Contract

/-- Golden–Thompson trace inequality for arbitrary real symmetric matrices. -/
theorem golden_thompson_trace_inequality : goldenThompsonTraceInequalityStatement := by
  intro n A B hA hB
  exact NumStability.HDP.Matrix.RealSpectral.exists_trace_bound_exponential_images_of_symmetric
    n A B hA hB

end NumStability.HDP.Contract
