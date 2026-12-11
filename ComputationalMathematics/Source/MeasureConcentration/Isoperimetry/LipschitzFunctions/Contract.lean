import ComputationalMathematics.Source.MeasureConcentration.Isoperimetry.LipschitzFunctions.Signature

/-!
# Proof of the properties of optimal Lipschitz constants

Each clause is a general fact about Lipschitz constants on metric spaces: real and
nonnegative constants exist together, the infimum of the nonnegative constants is
attained, and it vanishes on subsingleton domains. The contraction criterion is the
membership of the constant one.
-/

noncomputable section
namespace NumStability.HDP.Contract
open NumStability.HDP.Metric.LipschitzConstants

/-- Properties of real and nonnegative Lipschitz constants and of the optimal
nonnegative Lipschitz constant, for maps between arbitrary metric spaces. -/
theorem optimal_lipschitz_constant : optimalLipschitzConstantStatement := by
  intro α β _ _ f
  refine ⟨realAdmissible_nonempty_iff f, ?_, ?_, ?_⟩
  · intro h
    have hne := (realAdmissible_nonempty_iff f).mp h
    refine ⟨isLeast_sInf_nonnegativeAdmissible f hne, ?_⟩
    simpa only [nonnegativeAdmissible, Set.mem_ofPred_eq, zero_le_one,
      true_and, one_mul] using (mem_nonnegativeAdmissible_iff_sInf_le f hne 1).symm
  · intro h
    let : Subsingleton α := h
    exact sInf_nonnegativeAdmissible_subsingleton f
  · intro h
    let : Nontrivial α := h
    exact realAdmissible_eq_nonnegativeAdmissible f

end NumStability.HDP.Contract
