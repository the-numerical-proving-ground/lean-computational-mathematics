import ComputationalMathematics.HDP.Optimization.GrothendieckHilbert

/-! Frozen proof-free signature for. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

universe u

set_option linter.style.nameCheck false in
def hilbert_bilinear_norm_characterization_contract_type : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (K : ℝ),
    0 ≤ K →
      (UniversalUnitBound.{u} A K ↔ UniversalPiNormBound.{u} A K)


end NumStability.HDP.Contract
