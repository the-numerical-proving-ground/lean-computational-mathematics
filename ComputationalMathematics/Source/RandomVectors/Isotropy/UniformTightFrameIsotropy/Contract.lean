import ComputationalMathematics.Source.RandomVectors.Isotropy.UniformTightFrameIsotropy.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- --54: if `X` chooses a member of a
positive-size tight-frame family uniformly by index, then `sqrt (N / A) X` is
isotropic.  The index law agrees with the proof's normalized finite sum and
retains multiplicity if the indexed family repeats a vector. -/
theorem uniform_tight_frame_isotropy : uniform_tight_frame_isotropy_contract_type := by
  intro N n Ω _ μ X u A hFrame hX
  exact
    NumStability.HDP.Vector.FrameIsotropy.isIsotropic_scaled_of_hasUniformFrameLaw
      u A hFrame hX

set_option linter.style.nameCheck false in
theorem uniform_tight_frame_isotropy_contract : uniform_tight_frame_isotropy_contract_type :=
  uniform_tight_frame_isotropy


end NumStability.HDP.Contract
