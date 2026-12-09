import ComputationalMathematics.HDP.Vector.Gaussian

/-! Frozen contract signature for. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def gaussian_matrix_vector_law_contract_type : Prop :=
  ∀ {m n : ℕ} {Omega : Type*} [MeasurableSpace Omega]
      (mu : Measure Omega) [IsProbabilityMeasure mu]
      (G : Fin m → Fin n → Omega → ℝ)
      (u : EuclideanSpace ℝ (Fin n)),
    iIndepFun (fun i omega => fun j => G i j omega) mu →
      (∀ i, NumStability.HDP.Vector.Gaussian.IsStandardNormal mu (G i)) →
        ‖u‖ = 1 →
          NumStability.HDP.Vector.Gaussian.IsStandardNormal mu
            (fun i omega => ∑ j, G i j omega * u j)


end NumStability.HDP.Contract
