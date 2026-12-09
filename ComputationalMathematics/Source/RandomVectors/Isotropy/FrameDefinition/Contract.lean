import ComputationalMathematics.Source.RandomVectors.Isotropy.FrameDefinition.Signature

/-! finite frames and tight frames. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- A finite real family is a frame exactly when it admits positive approximate
Parseval bounds, and it is tight with bound `A` exactly when the two bounds
coincide at the positive value `A`. -/
theorem frame_definition : frame_definition_contract_type := by
  intro N n u
  constructor
  · rfl
  · intro A
    rfl

set_option linter.style.nameCheck false in
theorem frame_definition_contract : frame_definition_contract_type :=
  frame_definition


end NumStability.HDP.Contract
