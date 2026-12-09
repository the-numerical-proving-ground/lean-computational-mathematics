import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.HilbertBilinearNormCharacterization.Signature

/-! the unit-vector and homogeneous max-norm forms of the
Hilbert-space conclusion are equivalent. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

universe u

theorem hilbert_bilinear_norm_characterization :
    hilbert_bilinear_norm_characterization_contract_type.{u} := by
  intro m n A K
  exact universalUnitBound_iff_universalPiNormBound A K

set_option linter.style.nameCheck false in
theorem hilbert_bilinear_norm_characterization_contract :
    hilbert_bilinear_norm_characterization_contract_type.{u} :=
  hilbert_bilinear_norm_characterization


end NumStability.HDP.Contract
