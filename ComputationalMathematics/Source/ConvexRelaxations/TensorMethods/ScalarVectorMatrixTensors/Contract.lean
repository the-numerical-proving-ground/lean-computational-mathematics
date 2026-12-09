import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.ScalarVectorMatrixTensors.Signature

/-! scalars, vectors, and matrices are tensors; for matrices,
the tensor inner product is both `tr(Aᵀ B)` and the entrywise double sum. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem scalar_vector_matrix_tensors : scalar_vector_matrix_tensors_contract_type := by
  refine ⟨NumStability.HDP.Tensor.scalarTensor_bijective, ?_, ?_⟩
  · exact fun _ => NumStability.HDP.Tensor.vectorTensor_bijective
  · intro m n
    refine ⟨NumStability.HDP.Tensor.matrixTensor_bijective, ?_⟩
    intro A B
    exact ⟨NumStability.HDP.Tensor.inner_matrixTensor_eq_trace A B,
      NumStability.HDP.Tensor.trace_transpose_mul_eq_sum A B⟩

set_option linter.style.nameCheck false in
theorem scalar_vector_matrix_tensors_contract : scalar_vector_matrix_tensors_contract_type :=
  scalar_vector_matrix_tensors


end NumStability.HDP.Contract
