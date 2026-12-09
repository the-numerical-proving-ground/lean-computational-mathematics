import ComputationalMathematics.Source.RandomVectors.Isotropy.WeightedFrameIsotropy.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- if an isotropic random vector takes the
distinct values `x i` with positive probabilities `p i`, then the indexed
vectors `sqrt (p i) • x i` form a tight frame with bound one. -/
theorem weighted_frame_isotropy : weighted_frame_isotropy_contract_type := by
  intro N n Ω _ μ X p hp x _hpPos _hx hIso hLaw
  exact
    NumStability.HDP.Vector.FrameIsotropy.isTightFrame_sqrtWeights_of_hasFiniteWeightedVectorLaw
      p hp x hIso hLaw

set_option linter.style.nameCheck false in
theorem weighted_frame_isotropy_contract : weighted_frame_isotropy_contract_type :=
  weighted_frame_isotropy


end NumStability.HDP.Contract
