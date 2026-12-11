import ComputationalMathematics.Source.RandomMatrices.SpectralClustering.CommunityAdjacencyMeanDecomposition.Signature

/-!
# Proof of the two-community mean and noise decomposition

The configuration space is finite, so every adjacency entry is integrable. The entrywise
expectations are computed from the independent-edge law and coincide with the two-community
mean matrix, whose diagonal entries equal `p`. The pointwise decomposition is the identity
`A = D + (A - D)`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Graph.IndependentBernoulliAdjacency
open NumStability.HDP.Graph.CommunityNoiseExpectation

namespace NumStability.HDP.Contract.CommunityAdjacencyMeanDecomposition

/-- The adjacency matrix of the two-community random graph has integrable entries, mean
`communityMean σ p q` with diagonal `p`, and splits pointwise into mean plus noise. -/
theorem contract : Statement.{u} := by
  intro n _hn _heven σ _hbal p q hqp hp1 Ω _ μ _ X _hm hX
  let ρ := communityRate σ p q
  let hρ := communityRate_le_one σ p q hqp.le hp1
  have hentries (i j : Fin n) : Integrable (fun ω => adjacency (X ω) i j) μ := by
    have hf : Integrable (fun x : Configuration n => adjacency x i j) (law ρ hρ) :=
      Integrable.of_finite
    have hfmap : Integrable (fun x : Configuration n => adjacency x i j) (μ.map X) :=
      hX.map_eq.symm ▸ hf
    simpa only [Function.comp_def] using hfmap.comp_aemeasurable hX.aemeasurable
  have hmean : (fun i j => ∫ ω, adjacency (X ω) i j ∂μ) = communityMean σ p q := by
    calc
      _ = meanMatrix ρ := by
        ext i j
        exact realization_expectation ρ hρ hX i j
      _ = communityMean σ p q := (communityMean_eq_meanMatrix σ p q).symm
  refine ⟨hentries, hmean, ?_, ?_⟩
  · intro i
    rw [hmean]
    exact communityMean_diagonal σ p q i
  · intro ω
    exact signal_noise_identity (fun i j => ∫ z, adjacency (X z) i j ∂μ) (X ω)

end NumStability.HDP.Contract.CommunityAdjacencyMeanDecomposition
