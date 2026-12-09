import ComputationalMathematics.HDP.Scalar.IndependentSums.Hoeffding

/-!
Cross-split stable API for.

The semantic producer owns the canonical fair Bernoulli coupling, its
Rademacher pushforward law, and the defining moment facts.  This leaf exports
only the stable definition family.
-/

noncomputable section

namespace NumStability.HDP.Contract

open scoped NNReal

/-- Stable source-facing Rademacher law and defining facts. -/
noncomputable def rademacher_law :
    NumStability.HDP.Scalar.IndependentSums.Hoeffding.RademacherModelData :=
  NumStability.HDP.Scalar.IndependentSums.Hoeffding.rademacherModel

/-- Proposition-valued source interface for and its
immediately following affine Bernoulli characterization. -/
theorem rademacher_law_spec :
    rademacher_law.law (-1) = 1 / 2 ∧
      rademacher_law.law 1 = 1 / 2 ∧
      ∀ {p : ℝ≥0} (hp : p ≤ 1),
        PMF.map
            NumStability.HDP.Scalar.IndependentSums.Hoeffding.rademacherValue
            (PMF.bernoulli p hp) = rademacher_law.law ↔
          p = (1 / 2 : ℝ≥0) := by
  exact
    ⟨rademacher_law.mass_neg_one,
      rademacher_law.mass_one,
      rademacher_law.affine_bernoulli_iff⟩

end NumStability.HDP.Contract
