import ComputationalMathematics.Source.RandomVectors.Isotropy.TightFrameOuterProductIdentity.Contract
import ComputationalMathematics.Source.RandomVectors.Isotropy.TightFrameReconstruction.Signature

/-! contract for. -/

noncomputable section

open scoped BigOperators

namespace NumStability.HDP.Contract

/-- applying the tight-frame matrix identity
to a vector gives its frame expansion. -/
theorem tight_frame_reconstruction : tight_frame_reconstruction_contract_type := by
  intro N n u A hFrame x
  have hMatrix := congrArg (fun M => Matrix.mulVec M x) (tight_frame_outer_product_identity u A hFrame)
  simpa [Matrix.sum_mulVec, Matrix.vecMulVec_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] using hMatrix

set_option linter.style.nameCheck false in
theorem tight_frame_reconstruction_contract : tight_frame_reconstruction_contract_type :=
  tight_frame_reconstruction


end NumStability.HDP.Contract
