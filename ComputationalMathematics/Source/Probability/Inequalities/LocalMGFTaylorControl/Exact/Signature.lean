import ComputationalMathematics.Source.Probability.SubGaussianBounds.SubGaussianPropertyEquivalence.Signature
import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubExponentialCharacterizations.Signature
import ComputationalMathematics.Source.Probability.Inequalities.LocalMGFTaylorControl.Signature

/-!
# Exact frozen signature for Remark 2.7.9

The remark combines a local Taylor explanation with the exact standard-normal
MGF, the two characterization results it explicitly cites, and the `Exp(1)`
large-positive-parameter counterexample.  This file assembles those clauses
without introducing a dependency cycle in the reusable scalar modules.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

universe u

def local_mgf_taylor_control_exact_contract_type : Prop :=
  local_mgf_taylor_control_local_contract_type.{u} ∧
  (∀ lam : ℝ,
    (∫ x, Real.exp (lam * x) ∂(gaussianReal 0 1)) =
      Real.exp (lam ^ 2 / 2)) ∧
  sub_gaussian_property_equivalence_contract_type.{u, u} ∧
  sub_exponential_characterizations_contract_type.{u}

end NumStability.HDP.Contract
