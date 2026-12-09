import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianMatrixVectorPair.Signature
import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianMatrixVectorLaw.Contract
import ComputationalMathematics.HDP.Vector.LinearMarginals

/-! orthogonal images under a Gaussian matrix. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NumStability.HDP.Contract

/-- A Gaussian matrix sends two fixed orthogonal unit directions to independent
standard-Gaussian output vectors. -/
theorem gaussian_matrix_vector_pair : gaussian_matrix_vector_pair_contract_type := by
  intro m n Omega _ mu _ G u v hRows hRowLaw hu hv huv
  refine ⟨gaussian_matrix_vector_law mu G u hRows hRowLaw hu,
    gaussian_matrix_vector_law mu G v hRows hRowLaw hv, ?_⟩
  simpa [NumStability.HDP.Vector.linearMarginal] using
    NumStability.HDP.Vector.Gaussian.indepFun_rowwise_linearMarginals_of_isStandardNormal
      hRows hRowLaw u v huv

set_option linter.style.nameCheck false in
theorem gaussian_matrix_vector_pair_contract : gaussian_matrix_vector_pair_contract_type :=
  gaussian_matrix_vector_pair


end NumStability.HDP.Contract
