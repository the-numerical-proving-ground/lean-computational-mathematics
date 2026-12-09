import ComputationalMathematics.Source.RandomVectors.Isotropy.TightFrameOuterProductIdentity.Signature
import ComputationalMathematics.Source.RandomVectors.Isotropy.TightFrameMatrixCharacterization.Contract

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the outer products of a positive-size tight
frame with bound `A` sum to `A` times the identity matrix. -/
theorem tight_frame_outer_product_identity : tight_frame_outer_product_identity_contract_type := by
  intro N n u A hFrame
  exact (tight_frame_matrix_characterization u A hFrame.1).mp hFrame

set_option linter.style.nameCheck false in
theorem tight_frame_outer_product_identity_contract : tight_frame_outer_product_identity_contract_type :=
  tight_frame_outer_product_identity


end NumStability.HDP.Contract
