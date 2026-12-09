import ComputationalMathematics.Source.RandomVectors.Isotropy.TightFrameMatrixCharacterization.Signature

/-! the rank-one matrix identity for tight frames. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- A finite family is a tight frame with positive bound `A` if and only if its
rank-one outer products sum to `A` times the identity matrix. -/
theorem tight_frame_matrix_characterization : tight_frame_matrix_characterization_contract_type := by
  intro N n u A hA
  exact NumStability.HDP.Vector.Frame.isTightFrame_iff_sum_vecMulVec u hA

set_option linter.style.nameCheck false in
theorem tight_frame_matrix_characterization_contract : tight_frame_matrix_characterization_contract_type :=
  tight_frame_matrix_characterization


end NumStability.HDP.Contract
