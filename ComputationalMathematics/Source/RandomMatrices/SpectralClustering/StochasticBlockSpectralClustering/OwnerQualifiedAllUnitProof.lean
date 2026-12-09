import ComputationalMathematics.Source.RandomMatrices.SpectralClustering.StochasticBlockSpectralClustering.OwnerQualifiedAllUnitTarget

/-! Source-facing proof of the owner-qualified all-unit spectral-clustering target. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem stochasticBlockClustering_allUnit_proved :
    stochastic_block_spectral_clustering_owner_qualified_all_unit := by
  obtain ⟨C, hC, hSuccess⟩ :=
    BalancedFinSBMRecovery.exists_equal_fiber_unit_binary_classification_success
  refine ⟨C, hC, ?_⟩
  intro k hn θ community hBalanced hpq
  dsimp only
  intro hμ
  have hq : 0 < θ.q := by
    exact_mod_cast (lt_of_lt_of_le hμ (min_le_left _ _))
  exact hSuccess (2 * k) hn θ community
    ((hBalanced 0).trans (hBalanced 1).symm) hq hpq

end NumStability.HDP.Contract
