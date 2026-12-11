import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterTailBound.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterTailMeasure.Contract
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMomentGeneratingFunction.Contract

/-!
# Proof of the Ahlswede–Winter tail bound

Independence expressed through Borel events of matrices is equivalent to `iIndepFun`
(`independentMatrixEvents_iff`), so the bound follows from the formulation that uses
`iIndepFun`.
-/

noncomputable section
universe u

namespace NumStability.HDP.Contract.AhlswedeWinterTailBound

open MatrixLogMomentGeneratingFunction (independentMatrixEvents_iff)

theorem contract : Statement.{u} := by
  intro n N hn
  dsimp only
  intro Ω _ μ _ X K hm hsym hind hmean hbound t ht
  exact AhlswedeWinterTailMeasure.contract.{u} n N hn Ω μ X K hm hsym
    ((independentMatrixEvents_iff μ X).mp hind) hmean hbound t ht

end NumStability.HDP.Contract.AhlswedeWinterTailBound
