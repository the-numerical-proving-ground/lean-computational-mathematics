import ComputationalMathematics.Source.Probability.RandomGraphDegrees.ErdosRenyiModel.Contract
import ComputationalMathematics.HDP.Scalar.IndependentSums.GraphDegreeMean

/-!
# Contract: HDP expected vertex degree

Source-facing wrapper for the body claim on that every vertex
of `G(n,p)` has expected degree `(n - 1) p`.
-/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

/-- Every vertex in the Erdős--Rényi model `G(n,p)` has expected degree
`(n - 1) p`. -/
theorem expected_degree
    (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (v : Fin n) :
    ∫ G : SimpleGraph (Fin n),
        ((erdos_renyi n p).degree v G : ℝ)
      ∂(erdos_renyi n p).graphLaw =
        ((n - 1 : ℕ) : ℝ) * (p : ℝ) := by
  have h :=
    NumStability.HDP.Scalar.IndependentSums.Chernoff.binomialRandom_graphDegreeSum_mean
      p v
  rw [show (erdos_renyi n p).graphLaw =
      SimpleGraph.binomialRandom (Fin n) p by
        exact (erdos_renyi_spec n p).1]
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with G
  exact_mod_cast
    NumStability.HDP.Scalar.IndependentSums.Chernoff.erdosRenyiModel_degree_eq_graphDegreeSum
      n p v G

end NumStability.HDP.Contract
