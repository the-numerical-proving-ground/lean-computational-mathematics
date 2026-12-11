import ComputationalMathematics.HDP.Graph.CommunityNoiseExpectation

/-!
# Mean and noise decomposition of a two-community random graph

The random graph on `n` vertices has one independent Bernoulli edge indicator for every
unordered pair of vertices, each loop included once. The vertex count `n` is positive and
even, the vertices are split by a balanced labelling `σ` into two communities, and an edge
has probability `p` inside a community and `q` across communities, with `q < p ≤ 1`.

For every measurable random configuration with this law, on any probability space, each
entry of the adjacency matrix `A` is integrable, the matrix `D` of entrywise expectations
equals the two-community mean matrix `communityMean σ p q`, its diagonal entries equal `p`,
and `A = D + (A - D)` at every outcome. In finite dimension entrywise integrability is
equivalent to integrability of the matrix, and the two expectation matrices agree.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open NumStability
open NumStability.HDP.Graph.IndependentBernoulliAdjacency
open NumStability.HDP.Graph.CommunityNoiseExpectation
open scoped Classical BigOperators NNReal Matrix.Norms.Elementwise

namespace NumStability.HDP.Contract.CommunityAdjacencyMeanDecomposition

/-- For a balanced two-community labelling and `q < p ≤ 1`, the adjacency matrix of every
random graph with the independent-edge law has integrable entries, its entrywise expectation
is `communityMean σ p q` with diagonal `p`, and it is the sum of this mean and the centred
noise `A - D` at every outcome. -/
def Statement : Prop :=
    ∀ (n : ℕ), 0 < n → Even n →
    ∀ (σ : Fin n → Fin 2), Balanced σ →
    ∀ (p q : ℝ≥0) (hqp : q < p) (hp1 : p ≤ 1),
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → Configuration n), Measurable X →
      HasLaw X (law (communityRate σ p q)
        (communityRate_le_one σ p q hqp.le hp1)) μ →
      let A : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => adjacency (X ω)
      let D : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ ω, A ω i j ∂μ
      let R : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => A ω - D
      (∀ i j : Fin n, Integrable (fun ω => A ω i j) μ) ∧
        D = communityMean σ p q ∧
        (∀ i : Fin n, D i i = (p : ℝ)) ∧
        (∀ ω, A ω = D + R ω)

end NumStability.HDP.Contract.CommunityAdjacencyMeanDecomposition
